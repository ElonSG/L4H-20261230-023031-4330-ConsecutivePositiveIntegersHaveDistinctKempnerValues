import PrimePart

namespace KempnerDyadic

/-- The critical exponent of q is at least p when the two distinct
    primes p and q divide the common factorial index. -/
theorem critical_exponent {p q m j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hm : 0 < m) (hpm : p ∣ m) (hqm : q ∣ m)
    (hno : ¬ q^j ∣ (m-1).factorial) : p ≤ j := by
  have hc : q.Coprime p := hq.coprime_iff_not_dvd.mpr
    (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd))
  obtain ⟨a,ha⟩ := hc.mul_dvd_of_dvd_of_dvd hqm hpm
  have ha0 : 0 < a := by
    by_contra! h
    simp [show a=0 by omega] at ha
    omega
  let n := m-1
  have hdiv : p-1 ≤ n/q := by
    apply (Nat.le_div_iff_mul_le hq.pos).mpr
    have hbound := Nat.mul_le_mul_left (q*p) (show 1 ≤ a from ha0)
    rw [mul_one] at hbound
    have hq0 := hq.pos
    have he : (p-1)*q + q = q*p := by rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left q hp.pos),mul_comm]
    unfold n
    omega
  rw [hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)] at hno
  let b := Nat.log q n+2
  have ht : n/q ≤ n.factorial.factorization q := by
    rw [Nat.factorization_factorial hq (n:=n) (b:=b) (by dsimp [b]; omega)]
    have hx := Finset.single_le_sum (f:=fun i => n/q^i) (fun i _ => Nat.zero_le _)
      (Finset.mem_Ico.mpr (show 1 ≤ 1 ∧ 1 < b by dsimp [b]; omega))
    rw [pow_one] at hx
    exact hx
  unfold n at hdiv ht
  omega

theorem prime_part_upper_of_size {p u k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : u.Prime) (hu2 : u ≠ 2) (hk : 0 < k) (hsizeBound : p^(2^k)+1 < (2*2^k+1)^(p-1)) :
    ¬ sameKempnerValue (p^(2^k*u)) (p^(2^k*u)+1) := by
  intro h
  let r := 2^k*u
  have hr : 0 < r := by exact Nat.mul_pos (by positivity) hu.pos
  obtain ⟨m,hm,hf,hs,hmin⟩ := h
  change p^r ∣ m.factorial at hf
  change p^r+1 ∣ m.factorial at hs
  have hbound : m ≤ p*r := by
    by_contra! hb
    apply (hmin (p*r) (Nat.mul_pos hp.pos hr) hb).1
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_factorial_mul hp]
    omega
  have hm2 : 2 ≤ m := by
    by_contra! h
    have he := Nat.le_of_dvd (Nat.factorial_pos _) hf
    rw [show m=1 by omega] at he
    have hl : p ≤ p^r := by simpa using Nat.pow_le_pow_right hp.pos hr
    norm_num at he
    omega
  have hpm : p ∣ m := by
    by_contra hnd
    apply (hmin (m-1) (by omega) (by omega)).1
    apply ((hp.coprime_iff_not_dvd.mpr hnd).pow_left r).dvd_of_dvd_mul_left
    have hfac := Nat.factorial_succ (m-1)
    rw [show m-1+1=m by omega] at hfac
    rw [←hfac]
    exact hf
  have hsp : p^r+1 ∣ (m-1+1).factorial := by simpa [show m-1+1=m by omega] using hs
  obtain ⟨q,j,hq,hqm,hdiv,hno⟩ := critical_prime hsp (hmin (m-1) (by omega) (by omega)).2
  rw [show m-1+1=m by omega] at hqm
  have hqne : q ≠ p := by
    intro he
    subst q
    have hd : p ∣ p^r+1 := (by simpa using pow_dvd_pow p (show 1 ≤ j by
      by_contra! hh; simp [show j=0 by omega] at hno) : p ∣ p^j).trans hdiv
    have he : p ∣ p^r := by simpa using pow_dvd_pow p hr
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub hd he)
  have hj := critical_exponent hp hq hqne hm hpm hqm hno
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have hd : 4 ∣ p^r+1 := (show 4 ∣ 2^j from pow_dvd_pow 2 (by omega : 2 ≤ j)).trans hdiv
    have heven : 2 ∣ r := dvd_mul_of_dvd_left (dvd_pow_self 2 hk.ne') _
    obtain ⟨v,hv⟩ := heven
    rw [hv,mul_comm,pow_mul] at hd
    exact square_add_one_not_dvd_four _ hd
  have hqle : q ≤ r := by
    have hc := hp.coprime_iff_not_dvd.mpr
      (fun hd => hqne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm)
    exact Nat.le_of_mul_le_mul_left
      ((Nat.le_of_dvd hm (hc.mul_dvd_of_dvd_of_dvd hpm hqm)).trans hbound) hp.pos
  have hqdiv : q ∣ p^r+1 := (by simpa using pow_dvd_pow q (show 1 ≤ j by omega) : q ∣ q^j).trans hdiv
  obtain ⟨hqbase,hord⟩ := order_reduction hu hu2 hq hq2 hqle hqdiv
  have hsize := Nat.le_of_dvd (show 0 < q-1 by have := hq.two_le; omega) hord
  rw [pow_succ] at hsize
  have hpow := lift_back hq hq2 hu hu2 hqbase hdiv
  have hlow : (2*2^k+1)^(p-1) ≤ q^(j-1) :=
    (Nat.pow_le_pow_left (by omega : 2*2^k+1 ≤ q) _).trans
      (Nat.pow_le_pow_right hq.pos (by omega))
  exact hsizeBound.not_ge (hlow.trans (Nat.le_of_dvd (by positivity) hpow))

theorem prime_part_upper {p u k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : u.Prime) (hu2 : u ≠ 2) (hk : 0 < k) (hle : 2^k ≤ p) :
    ¬ sameKempnerValue (p^(2^k*u)) (p^(2^k*u)+1) := by
  have hD : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hne : 2^k ≠ 3 := by
    intro he
    have hd : 2 ∣ 2^k := dvd_pow_self 2 hk.ne'
    omega
  exact prime_part_upper_of_size hp hp3 hu hu2 hk (size_bound hp3 hD hne hle)

private theorem square_bound {p : ℕ} (hp : 8 ≤ p) : 2*p^2 ≤ 2^(p-1) := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [show p+1-1=p-1+1 by omega, pow_succ 2 (p-1)]
    nlinarith

theorem prime_part_upper_next {p u k : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hu : u.Prime) (hu2 : u ≠ 2) (hk : 0 < k) (he : 2^k = p+1) :
    ¬ sameKempnerValue (p^(2^k*u)) (p^(2^k*u)+1) := by
  apply prime_part_upper_of_size hp (by omega) hu hu2 hk
  rw [he]
  by_cases h : p = 7
  · subst p
    decide
  have hpow : 1 < p^(p+1) := one_lt_pow₀ (by omega) (by omega)
  have hbound : 2*p^(p+1) ≤ (2*p)^(p-1) := by
    rw [show p+1=p-1+2 by omega, pow_add, mul_pow, mul_left_comm, mul_comm (p^(p-1))]
    exact Nat.mul_le_mul_right _ (square_bound (by omega))
  have hlast := Nat.pow_le_pow_left (show 2*p ≤ 2*(p+1)+1 by omega) (p-1)
  omega

end KempnerDyadic
#print axioms KempnerDyadic.prime_part_upper_of_size
#print axioms KempnerDyadic.prime_part_upper
#print axioms KempnerDyadic.prime_part_upper_next
