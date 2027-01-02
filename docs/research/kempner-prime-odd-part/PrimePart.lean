import DyadicKempner
import Mathlib

namespace KempnerDyadic

theorem order_reduction {p u q k : ℕ} (hu : u.Prime) (hu2 : u ≠ 2) (hq : q.Prime)
    (hq2 : q ≠ 2) (hle : q ≤ 2^k*u) (hd : q ∣ p^(2^k*u)+1) :
    q ∣ p^(2^k)+1 ∧ 2^(k+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let D := 2^k
  let b := (p:ZMod q)^D
  have hpow : b^u = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at h
    rw [pow_mul] at h
    unfold b D
    linear_combination h
  have hne : b ≠ 0 := by
    intro hz
    rw [hz,zero_pow hu.ne_zero] at hpow
    exact one_ne_zero (neg_eq_zero.mp hpow.symm)
  have hdiv : orderOf b ∣ 2*u := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,hpow]
    norm_num
  have hdq := ZMod.orderOf_dvd_card_sub_one hne
  have he := two_pow_dvd_sub_one (b:=p^u) (k:=k) hq hq2 (by
    rw [←pow_mul, mul_comm]
    exact hd)
  have hc : u.Coprime (orderOf b) := by
    apply hu.coprime_iff_not_dvd.mpr
    intro h
    have hdu := h.trans hdq
    have hcop : (2^(k+1)).Coprime u := (hu.coprime_iff_not_dvd.mpr
      (fun hh => hu2 ((Nat.prime_dvd_prime_iff_eq hu Nat.prime_two).mp hh))).symm.pow_left _
    have hbound := Nat.le_of_dvd (show 0 < q-1 by have := hq.two_le; omega)
      (hcop.mul_dvd_of_dvd_of_dvd he hdu)
    rw [pow_succ, mul_assoc, mul_comm 2 u, ← mul_assoc] at hbound
    have hqpos := hq.two_le
    omega
  have h2 : orderOf b ∣ 2 := hc.symm.dvd_of_dvd_mul_right hdiv
  have he2 := orderOf_dvd_iff_pow_eq_one.mp h2
  have huodd : Odd u := hu.odd_of_ne_two hu2
  obtain ⟨j,hj⟩ := huodd
  rw [hj,pow_succ,pow_mul,he2,one_pow,one_mul] at hpow
  refine ⟨(ZMod.natCast_eq_zero_iff _ _).mp ?_,he⟩
  push_cast
  change b + 1 = 0
  rw [hpow,neg_add_cancel]

theorem lift_back {p q D u j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hu : u.Prime) (hu2 : u ≠ 2) (h : q ∣ p^D+1)
    (hj : q^j ∣ p^(D*u)+1) : q^(j-1) ∣ p^D+1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact u.Prime := ⟨hu⟩
  have hnd : ¬q ∣ p^D := by
    intro hd
    exact hq.not_dvd_one (by simpa using Nat.dvd_sub h hd)
  have hv := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) h hnd (hu.odd_of_ne_two hu2)
  rw [one_pow,←pow_mul] at hv
  have hunit : padicValNat q u ≤ 1 := by
    by_cases he : q = u
    · subst u; simp
    · rw [padicValNat_primes he]
      omega
  rw [padicValNat_dvd_iff] at hj ⊢
  right
  rcases hj with hj|hj
  · omega
  · omega

theorem size_bound {p D : ℕ} (hp : 3 ≤ p) (hD : 2 ≤ D) (hne : D ≠ 3) (hle : D ≤ p) :
    p^D+1 < (2*D+1)^(p-1) := by
  by_cases hd : D = 2
  · subst D
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ p hp ih =>
      rw [show p+1-1=p-1+1 by omega,pow_succ (2*2+1) (p-1)]
      specialize ih (by omega)
      rw [show 2*2+1=5 by decide] at ih ⊢
      nlinarith
  have hd3 : 3 ≤ D := by omega
  have hlog := Real.log_div_self_antitoneOn
    (show (D:ℝ) ∈ Set.Ici (Real.exp 1) from Real.exp_one_lt_d9.le.trans
      (by exact (show (2.7182818286:ℝ) ≤ 3 by norm_num).trans (by exact_mod_cast hd3)))
    (show (p:ℝ) ∈ Set.Ici (Real.exp 1) from Real.exp_one_lt_d9.le.trans
      (by exact (show (2.7182818286:ℝ) ≤ 3 by norm_num).trans (by exact_mod_cast hp)))
    (show (D:ℝ) ≤ p by exact_mod_cast hle)
  have hpow : p^D ≤ D^p := by
    have hd' : 0 < (D:ℝ) := by positivity
    have hp' : 0 < (p:ℝ) := by positivity
    have h := (div_le_div_iff₀ hp' hd').mp hlog
    have h' : (p:ℝ)^D ≤ (D:ℝ)^p := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow,Real.log_pow]
      linarith
    exact_mod_cast h'
  have hp4 : 4 ≤ p := by omega
  have hw : 2*p ≤ 2^(p-1) := by
    clear hpow hlog hle hp
    induction p, hp4 using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [show n+1-1=n-1+1 by omega,pow_succ]
      omega
  have hx : 2*D^p ≤ (2*D)^(p-1) := by
    rw [show D^p=D^(p-1)*D by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)],mul_pow]
    rw [mul_left_comm 2, mul_comm (D^(p-1))]
    exact Nat.mul_le_mul_right _ (by omega)
  have hpos : 1 < p^D := by
    exact one_lt_pow₀ (by omega) (by omega)
  have hrest := Nat.pow_le_pow_left (show 2*D ≤ 2*D+1 by omega) (p-1)
  omega

end KempnerDyadic
