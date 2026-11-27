import FormalConjectures.ErdosProblems.«902»

-- Credit: @shivareddy42

namespace OMA.Szekeres

open Finset Erdos902

private theorem dominate_subset {m n : ℕ} {G : Digraph (Fin m)} (hm : n ≤ m)
    (hS : HasPropertyS G n) (s : Finset (Fin m)) (hs : s.card ≤ n) :
    ∃ x ∉ s, ∀ y ∈ s, G.Adj x y := by
  obtain ⟨t, hst, _, ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by simpa using hm)
  obtain ⟨x, hx, h⟩ := hS t ht
  exact ⟨x, fun hxs => hx (hst hxs), fun y hy => h y (hst hy)⟩

/-- At some vertex of any nonempty subtournament, the out-degree is at least the in-degree. -/
private theorem small_indegree {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hT : G.IsTournament) (D : Finset V) (hne : D.Nonempty) :
    ∃ x ∈ D, 2 * (D.filter fun y => G.Adj y x).card + 1 ≤ D.card := by
  classical
  let i (x : V) := (D.filter fun y => G.Adj y x).card
  let o (x : V) := (D.filter fun y => G.Adj x y).card
  have balance : ∑ x ∈ D, i x = ∑ x ∈ D, o x := by
    simp only [i, o, card_filter]
    rw [sum_comm]
  obtain ⟨x,hx,hio⟩ : ∃ x ∈ D, i x ≤ o x := by
    by_contra! h
    exact (ne_of_lt (sum_lt_sum_of_nonempty hne h)) balance.symm
  have split : (D.filter fun y => G.Adj y x) ∪ (D.filter fun y => G.Adj x y) = D.erase x := by
    ext y
    by_cases he : y = x
    · subst y; simp [hT.1]
    · simp [he, hT.2 y x he]
      tauto
  have disj : Disjoint (D.filter fun y => G.Adj y x) (D.filter fun y => G.Adj x y) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    have h := (mem_filter.mp hy).2
    have ne : y ≠ x := fun e => hT.1 x (e ▸ h)
    exact (hT.2 y x ne).mp h (mem_filter.mp hy').2
  have hsum : i x + o x + 1 = D.card := by
    rw [← card_erase_add_one hx, ← split, card_union_of_disjoint disj]
  exact ⟨x, hx, by change 2 * i x + 1 ≤ D.card; omega⟩

open scoped Classical in
/-- Szekeres and Szekeres (1965). Count common predecessors, starting with sets
of size less than n and inducting backwards to the empty set. -/
private theorem host_bound {m n : ℕ} (hm : n ≤ m) (G : Digraph (Fin m))
    (hT : G.IsTournament) (hS : HasPropertyS G n) :
    ∀ d (A : Finset (Fin m)), A.card + d < n →
      (n + 2) * 2 ^ d ≤ (univ.filter fun y => ∀ a ∈ A, G.Adj y a).card + 1 := by
  classical
  intro d
  induction d with
  | zero =>
    intro A hA
    let D := univ.filter fun y => ∀ a ∈ A, G.Adj y a
    simp only [pow_zero, mul_one]
    change n + 2 ≤ D.card + 1
    by_contra! h
    obtain ⟨z, _, hz⟩ := dominate_subset hm hS D (by omega)
    obtain ⟨y, hy, hyall⟩ := dominate_subset hm hS (insert z A)
      ((card_insert_le z A).trans (by omega))
    have hyD : y ∈ D := mem_filter.mpr ⟨mem_univ _, fun a ha => hyall a (mem_insert_of_mem ha)⟩
    have hyz := hyall z (mem_insert_self _ _)
    have hne : y ≠ z := fun e => hy (e ▸ mem_insert_self _ _)
    exact (hT.2 y z hne).mp hyz (hz y hyD)
  | succ d ih =>
    intro A hA
    let D := univ.filter fun y => ∀ a ∈ A, G.Adj y a
    obtain ⟨u, _, hu⟩ := dominate_subset hm hS A (by omega)
    obtain ⟨x,hx,hdeg⟩ := small_indegree G hT D ⟨u, mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    have hcard := card_insert_le x A
    have hv := ih (insert x A) (by omega)
    have eqset : (univ.filter fun y => ∀ a ∈ insert x A, G.Adj y a) =
        D.filter (fun y => G.Adj y x) := by ext y; simp [D, and_comm]
    rw [eqset] at hv
    change (n+2) * 2^(d+1) ≤ D.card + 1
    rw [pow_succ, ← mul_assoc]
    omega

theorem order_bound {m n : ℕ} (hn : 0 < n) (hm : n ≤ m) (G : Digraph (Fin m))
    (hT : G.IsTournament) (hS : HasPropertyS G n) : (n+2)*2^(n-1) ≤ m+1 := by
  simpa using host_bound hm G hT hS (n-1) ∅ (by simp; omega)

end OMA.Szekeres
open Finset Erdos902 Filter

/-- A vertex names a label and a set of at most n labels it wants to dominate.
A fresh label lets a single vertex realize all required edges to a given n-set. -/
private theorem exists_host (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n := by
  classical
  let M := n * (n+1) + 1
  let V := Fin M × {s : Finset (Fin M) // s.card ≤ n}
  let e := (Fintype.equivFin V).symm
  let forced (x y : Fin (Fintype.card V)) :=
    (e y).1 ∈ (e x).2.val ∧ (e x).1 ∉ (e y).2.val
  have asymm {x y} (h : forced x y) : ¬ forced y x := fun k => h.2 k.1
  let G : Digraph (Fin (Fintype.card V)) :=
    ⟨fun x y => forced x y ∨ (¬ forced y x ∧ x < y)⟩
  have hT : G.IsTournament := by
    constructor
    · intro x
      simp [G, forced]
    · intro x y hxy
      by_cases h : forced x y
      · simp [G, h, asymm h]
      by_cases h' : forced y x
      · simp [G, h', h]
      simp only [G, h, h', not_false_eq_true, true_and, false_or, not_lt]
      exact lt_iff_le_and_ne.trans (and_iff_left hxy)
  let embed (i : Fin M) : V := (i, ⟨∅, by simp⟩)
  have hcard := Fintype.card_le_of_injective embed (fun x y h => congrArg Prod.fst h)
  simp only [Fintype.card_fin] at hcard
  refine ⟨_, le_trans (show n ≤ M by dsimp [M]; nlinarith) hcard, G, hT, ?_⟩
  intro E hE
  let labels (v : Fin (Fintype.card V)) := insert (e v).1 (e v).2.val
  let B := E.biUnion labels
  have hb : B.card < M := calc
    B.card ≤ ∑ v ∈ E, (labels v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ E, (n+1) := sum_le_sum fun v _ =>
      (card_insert_le _ _).trans (Nat.add_le_add_right (e v).2.property 1)
    _ < M := by simp [hE, M]
  obtain ⟨z, hz⟩ : ∃ z : Fin M, z ∉ B := by
    by_contra! hall
    have h := card_le_card (show univ ⊆ B from fun i _ => hall i)
    simp only [card_univ, Fintype.card_fin] at h
    omega
  let S := E.image fun v => (e v).1
  have hs : S.card ≤ n := card_image_le.trans hE.le
  let w := e.symm (z, ⟨S, hs⟩)
  have hdom : ∀ b ∈ E, G.Adj w b := by
    intro b hb'
    apply Or.inl
    simp only [forced, w, Equiv.apply_symm_apply]
    exact ⟨mem_image_of_mem _ hb', fun h => hz (mem_biUnion.mpr ⟨b, hb', mem_insert_of_mem h⟩)⟩
  exact ⟨w, fun hw => hT.1 w (hdom w hw), hdom⟩

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.szekeres_lower := by
  refine ⟨1/2, by norm_num, eventually_atTop.2 ⟨1, ?_⟩⟩
  intro n hn
  have hmem := Nat.sInf_mem (s := {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m),
    G.IsTournament ∧ HasPropertyS G n}) (exists_host n)
  change n ≤ f n ∧ ∃ G : Digraph (Fin (f n)), G.IsTournament ∧ HasPropertyS G n at hmem
  obtain ⟨hm, G, hT, hS⟩ := hmem
  have h := OMA.Szekeres.order_bound hn hm G hT hS
  have hpow : 2 ^ n = (2 : ℕ) ^ (n-1) * 2 := by
    conv_lhs => rw [show n = n-1+1 by omega, pow_succ]
  have hnat : n * 2^n ≤ 2 * f n := by
    rw [hpow]
    nlinarith [show 0 < (2 : ℕ)^(n-1) by positivity]
  have hreal : (n : ℝ) * 2^n ≤ 2 * (f n : ℝ) := by exact_mod_cast hnat
  linarith
