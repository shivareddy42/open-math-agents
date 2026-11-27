import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R1

/-! # The second moment of capped distance multiplicities
Credit: @shivareddy42. We formalize the modular counting argument suggested
by @OrangeHeadz in the reduction. -/

open Finset EuclideanGeometry

private def deficit (n x : ℕ) : ℝ := (x : ℝ) * (n - (x : ℝ))

/-- Adding a multiplicity cannot increase the total deficit when the sum is
replaced by its residue modulo the cap. -/
private theorem deficit_add {n a b : ℕ} (ha : a < n) (hb : b ≤ n) :
    deficit n ((a+b) % n) ≤ deficit n a + deficit n b := by
  by_cases h : a+b < n
  · rw [Nat.mod_eq_of_lt h]
    unfold deficit
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b)]
  · have hn : n ≤ a+b := by omega
    rw [Nat.mod_eq_sub_mod hn, Nat.mod_eq_of_lt (by omega)]
    unfold deficit
    rw [Nat.cast_sub hn, Nat.cast_add]
    have ha' : (a : ℝ) ≤ n := by exact_mod_cast ha.le
    have hb' : (b : ℝ) ≤ n := by exact_mod_cast hb
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]

private theorem deficit_sum {ι : Type*} (f : ι → ℕ) (s : Finset ι) {n : ℕ}
    (hn : 0 < n) (hcap : ∀ i ∈ s, f i ≤ n) :
    deficit n ((∑ i ∈ s, f i) % n) ≤ ∑ i ∈ s, deficit n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deficit]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [Nat.add_comm (f i), ← Nat.mod_add_mod]
    have hrest := ih (fun j hj => hcap j (mem_insert_of_mem hj))
    have hstep := deficit_add (Nat.mod_lt (∑ j ∈ s, f j) hn) (hcap i (mem_insert_self i s))
    linarith only [hstep, hrest]

theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1.H2 := by
  classical
  intro n P hP hcap
  let f := distanceMultiplicity P
  let s := distanceSet P
  have hsum : ∑ i ∈ s, f i = n.choose 2 := by
    simpa [f, s, hP] using sum_distanceMultiplicity P
  have hr : (∑ i ∈ s, (f i : ℝ)) = (n : ℝ) * (n-1) / 2 := by
    rw [← Nat.cast_choose_two]
    exact_mod_cast hsum
  have hid : (∑ i ∈ s, deficit n (f i)) =
      (n : ℝ) * (∑ i ∈ s, (f i : ℝ)) - ∑ i ∈ s, (f i : ℝ)^2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold deficit; ring
  rw [hr] at hid
  change (∑ i ∈ s, (f i : ℝ)^2) ≤ _
  by_cases hn : n = 0
  · have hempty : P = ∅ := card_eq_zero.mp (hP.trans hn)
    subst P
    simp [hn, s, distanceSet]
  have h := deficit_sum f s (Nat.pos_of_ne_zero hn) hcap
  rw [hsum, hid] at h
  split_ifs with hodd
  · have hpos : 0 ≤ deficit n (n.choose 2 % n) := by
      apply mul_nonneg (Nat.cast_nonneg _)
      exact sub_nonneg.mpr (by exact_mod_cast (Nat.mod_lt (n.choose 2) (Nat.pos_of_ne_zero hn)).le)
    nlinarith
  · let k := n / 2
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hn' : n = 2*k := by dsimp [k]; omega
    have hc : n.choose 2 = n*(k-1) + k := by
      apply (Nat.cast_injective (R := ℝ))
      rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]
      have hnk : (n : ℝ) = 2 * k := by exact_mod_cast hn'
      push_cast
      rw [hnk]
      ring
    have hmod : n.choose 2 % n = k := by
      rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at h
    have hnk : (n : ℝ) = 2 * k := by exact_mod_cast hn'
    unfold deficit at h
    rw [hnk] at h ⊢
    linarith only [h]
