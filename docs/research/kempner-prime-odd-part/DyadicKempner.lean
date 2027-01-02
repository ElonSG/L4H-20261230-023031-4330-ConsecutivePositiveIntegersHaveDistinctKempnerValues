import Target
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace KempnerDyadic

theorem two_pow_dvd_sub_one {b q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdiv : q ∣ b ^ (2 ^ k) + 1) : 2 ^ (k + 1) ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hadd : (b : ZMod q) ^ (2 ^ k : ℕ) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hdiv
  have hpow : (b : ZMod q) ^ (2 ^ k : ℕ) = -1 := by linear_combination hadd
  have hne : (b : ZMod q) ≠ 0 := by
    intro hz
    have hpositive : 0 < (2 ^ k : ℕ) := by positivity
    rw [hz, zero_pow hpositive.ne'] at hpow
    exact one_ne_zero (neg_eq_zero.mp hpow.symm)
  have hminus : (-1 : ZMod q) ≠ 1 := by
    intro hone
    have hqdiv : q ∣ 2 := by
      apply (ZMod.natCast_eq_zero_iff 2 q).1
      push_cast
      linear_combination -hone
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqdiv)
  have hord₂ : orderOf (b : ZMod q) ∣ 2 ^ (k + 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ (2 : ℕ), pow_mul, hpow]
    norm_num
  have hord₁ : ¬ orderOf (b : ZMod q) ∣ 2 ^ k := by
    rw [orderOf_dvd_iff_pow_eq_one, hpow]
    exact hminus
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord₂
  have hjk : j = k + 1 := by
    by_contra! h
    exact hord₁ (he ▸ pow_dvd_pow _ (by omega : j ≤ k))
  rw [hjk] at he
  rw [← he]
  exact ZMod.orderOf_dvd_card_sub_one hne

theorem critical_prime {a t : ℕ} (hf : a ∣ (t + 1).factorial) (hp : ¬ a ∣ t.factorial) :
    ∃ q j : ℕ, q.Prime ∧ q ∣ t + 1 ∧ q ^ j ∣ a ∧ ¬ q ^ j ∣ t.factorial := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hp
  push Not at hp
  obtain ⟨q, j, hq, hd, hn⟩ := hp
  have hm : q ∣ t + 1 := by
    by_contra! hnot
    have hc := (hq.coprime_iff_not_dvd.mpr hnot).pow_left j
    apply hn
    rw [Nat.factorial_succ] at hf
    exact hc.dvd_of_dvd_mul_left (hd.trans hf)
  exact ⟨q, j, hq, hm, hd, hn⟩

theorem square_add_one_not_dvd_four (b : ℕ) : ¬ 4 ∣ b ^ 2 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have hlt := Nat.mod_lt b (by decide : 0 < 4)
  interval_cases h : b % 4 <;> decide

theorem upper_neighbor_of_prime_exclusion {p k t : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hevenOrOne : 0 < k ∨ t = 1)
    (hexclude : ∀ q : ℕ, q.Prime → 2 ^ (k + 1) ∣ q - 1 → 2 ^ k * t < q) :
    ¬ sameKempnerValue (p ^ (2 ^ k * t)) (p ^ (2 ^ k * t) + 1) := by
  intro h
  let r : ℕ := 2 ^ k * t
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨m, hm, hfirst, hsecond, hminimal⟩ := h
  change p ^ r ∣ m.factorial at hfirst
  change p ^ r + 1 ∣ m.factorial at hsecond
  have hpbound : p ^ r ∣ (p * r).factorial := by
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_factorial_mul hp]
    omega
  have hbound : m ≤ p * r := by
    by_contra! hb
    exact (hminimal (p * r) (Nat.mul_pos hp.pos hr) hb).1 hpbound
  have hm2 : 2 ≤ m := by
    by_contra! hsmall
    have hle := Nat.le_of_dvd (Nat.factorial_pos _) hfirst
    have hp2 : p ≤ p ^ r := by
      simpa using (pow_le_pow_right₀ hp.one_lt.le (show 1 ≤ r by omega))
    have hm1 : m = 1 := by omega
    rw [hm1] at hle
    norm_num at hle
    exact hp.one_lt.not_ge (hp2.trans hle)
  have hpd : p ∣ m := by
    by_contra! hnot
    have hc := (hp.coprime_iff_not_dvd.mpr hnot).pow_left r
    have hd : p ^ r ∣ m * (m - 1).factorial := by
      have hx : p ^ r ∣ (m - 1 + 1).factorial := by simpa [show m - 1 + 1 = m by omega] using hfirst
      rw [Nat.factorial_succ, show m - 1 + 1 = m by omega] at hx
      exact hx
    exact (hminimal (m - 1) (by omega) (by omega)).1 (hc.dvd_of_dvd_mul_left hd)
  have hs : p ^ r + 1 ∣ (m - 1 + 1).factorial := by simpa [show m - 1 + 1 = m by omega] using hsecond
  have hns : ¬ p ^ r + 1 ∣ (m - 1).factorial := (hminimal (m - 1) (by omega) (by omega)).2
  obtain ⟨q, j, hq, hqd, hpow, hnpow⟩ := critical_prime hs hns
  rw [show m - 1 + 1 = m by omega] at hqd
  have hj : 0 < j := by
    by_contra! hj
    have he : j = 0 := by omega
    subst j
    simp at hnpow
  have hqdiv : q ∣ p ^ r + 1 := by
    apply dvd_trans _ hpow
    simpa using pow_dvd_pow q (show 1 ≤ j by omega)
  have hne : q ≠ p := by
    intro he
    subst q
    have hself : p ∣ p ^ r := by simpa using pow_dvd_pow p (show 1 ≤ r by omega)
    have h1 := Nat.dvd_sub hqdiv hself
    rw [Nat.add_sub_cancel_left] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have hqle : q ≤ r := by
    obtain ⟨v, hv⟩ := hpd
    have hqt := (hq.dvd_mul.mp (hv ▸ hqd)).resolve_left
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd))
    have hl : v ≤ r := Nat.le_of_mul_le_mul_left (hv ▸ hbound) hp.pos
    exact (Nat.le_of_dvd (by nlinarith) hqt).trans hl
  have hk : 0 < k := by
    rcases hevenOrOne with hpos | ht1
    · exact hpos
    · by_contra! hsmall
      have hk0 : k = 0 := by omega
      simp [r, hk0, ht1] at hqle
      exact hq.one_lt.not_ge hqle
  by_cases hq2 : q = 2
  · subst q
    have heven : 2 ∣ r := by
      apply dvd_mul_of_dvd_left _ t
      exact (pow_one (2 : ℕ)) ▸ pow_dvd_pow 2 (show 1 ≤ k by omega)
    have hr2 := Nat.le_of_dvd hr heven
    have hm3 : 3 ≤ m := by
      by_contra! hsmall
      have he : m = 2 := by omega
      have hle := Nat.le_of_dvd (Nat.factorial_pos _) hfirst
      rw [he] at hle
      norm_num at hle
      have hbig : 4 ≤ p ^ r := (pow_le_pow_left₀ (by decide : 0 ≤ 2) hp.two_le 2).trans
        (pow_le_pow_right₀ hp.one_lt.le hr2)
      omega
    have hj2 : 2 ≤ j := by
      by_contra! hn
      have he : j = 1 := by omega
      rw [he, pow_one] at hnpow
      exact hnpow (Nat.dvd_factorial (by decide) (by omega))
    have hd : 4 ∣ p ^ r + 1 := dvd_trans (pow_dvd_pow 2 hj2) hpow
    obtain ⟨v, hv⟩ := heven
    rw [hv, mul_comm, pow_mul] at hd
    exact square_add_one_not_dvd_four (p ^ v) hd
  · have hgroup : p ^ r = (p ^ t) ^ (2 ^ k : ℕ) := by
      dsimp [r]
      rw [mul_comm, pow_mul]
    rw [hgroup] at hqdiv
    exact (hexclude q hq (two_pow_dvd_sub_one hq hq2 hqdiv)).not_ge hqle

theorem upper_neighbor {p k : ℕ} (hp : p.Prime) :
    ¬ sameKempnerValue (p ^ (2 ^ k)) (p ^ (2 ^ k) + 1) := by
  simpa only [mul_one] using upper_neighbor_of_prime_exclusion (k := k) (t := 1)
    hp (by decide) (Or.inr rfl) (by
      intro q hq hd
      have hl := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q - 1) hd
      rw [pow_succ (2 : ℕ)] at hl
      omega)

theorem upper_neighbor_triple {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hn : ¬ Nat.Prime (2 ^ (k + 1) + 1)) :
    ¬ sameKempnerValue (p ^ (2 ^ k * 3)) (p ^ (2 ^ k * 3) + 1) := by
  apply upper_neighbor_of_prime_exclusion hp (by decide) (Or.inl hk)
  intro q hq hdiv
  obtain ⟨v, hv⟩ := hdiv
  rw [pow_succ (2 : ℕ)] at hv
  have hv0 : v ≠ 0 := by have hq2 := hq.two_le; rintro rfl; simp at hv; omega
  rcases eq_or_ne v 1 with rfl | hv1
  · simp at hv
    exact (hn (by rwa [pow_succ (2 : ℕ), ← hv, Nat.sub_add_cancel hq.one_lt.le])).elim
  · have hv2 : 2 ≤ v := by omega
    have hmul := Nat.mul_le_mul_left (2 ^ k * 2) hv2
    have hb : 0 < (2 : ℕ) ^ k := by positivity
    rw [← hv] at hmul
    omega

theorem upper_neighbor_twelve {p : ℕ} (hp : p.Prime) :
    ¬ sameKempnerValue (p ^ 12) (p ^ 12 + 1) :=
  upper_neighbor_triple (k := 2) hp (by decide) (by decide)

theorem upper_neighbor_forty_eight {p : ℕ} (hp : p.Prime) :
    ¬ sameKempnerValue (p ^ 48) (p ^ 48 + 1) :=
  upper_neighbor_triple (k := 4) hp (by decide) (by decide)

theorem upper_neighbor_three_times_four_pow {p u : ℕ} (hp : p.Prime) (hu : 0 < u) :
    ¬ sameKempnerValue (p ^ (4 ^ u * 3)) (p ^ (4 ^ u * 3) + 1) := by
  have he : (2 : ℕ) ^ (u * 2) = 4 ^ u := by rw [mul_comm, pow_mul]; norm_num
  rw [← he]
  apply upper_neighbor_triple hp (by omega)
  intro hprime
  have hmod : 4 ^ u ≡ 1 [MOD 3] := by
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow u
  have hd : 3 ∣ 2 ^ (u * 2 + 1) + 1 := by
    rw [pow_succ, he, ← Nat.modEq_zero_iff_dvd]
    exact ((hmod.mul_right 2).add_right 1).trans (by decide)
  have hq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hprime).mp hd
  have hl : (4 : ℕ) ≤ 4 ^ u := by
    simpa using pow_le_pow_right₀ (by decide : 1 ≤ (4 : ℕ)) (show 1 ≤ u by omega)
  rw [pow_succ, he] at hq
  omega

#print axioms upper_neighbor
#print axioms upper_neighbor_triple
#print axioms upper_neighbor_three_times_four_pow

end KempnerDyadic
