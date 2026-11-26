/-
Copyright 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib

/-!
# Formal Proof of Gus Wiseman's Conjecture on OEIS A261041

In the On-Line Encyclopedia of Integer Sequences entry [A261041](https://oeis.org/A261041):
* **Primary definition** (Alois P. Heinz, Aug 09 2015):
  $a(n)$ is the number of set partitions of subsets of $\{1, \dots, n\}$ in which consecutive
  integers $x$ and $x + 1$ are required to lie in different parts (blocks).
* **Gus Wiseman's Conjecture** (Nov 25 2019):
  $a(n)$ also equals the number of set partitions of $\{1, \dots, n + 1\}$ satisfying the
  1-gap closure condition: whenever $x$ and $x + 2$ belong to the same block, $x + 1$ also
  belongs to that block.

In this file we give a complete, `sorry`-free, axiom-clean formal proof in Lean 4 + Mathlib of:
1. **Refined Block-Count Theorem (`wiseman_conjecture_refined`)**:
   For all $n, k \in \mathbb{N}$, the number of non-consecutive partial set partitions of
   $\{1, \dots, n\}$ with $k$ blocks equals the number of 1-gap-closed set partitions of
   $\{1, \dots, n + 1\}$ with $k + 1$ blocks.
2. **Gus Wiseman's Conjecture (`wiseman_conjecture`)**:
   For all $n \in \mathbb{N}$, `a n = wisemanCount n`.
-/

set_option warn.sorry true
set_option autoImplicit false

open Finset

namespace OeisA261041

/-! ## 1. Faithful Combinatorial Definitions -/

/-- `IsSetPartition S P` holds when `P` is a set partition of the finite set `S`:
every block in `P` is nonempty, distinct blocks are pairwise disjoint, and the union
of all blocks in `P` equals `S`. -/
def IsSetPartition (S : Finset ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
  P.biUnion id = S

instance instDecidableIsSetPartition (S : Finset ℕ) (P : Finset (Finset ℕ)) :
    Decidable (IsSetPartition S P) := by
  unfold IsSetPartition
  infer_instance

/-- The finite set of set partitions of `S` in which consecutive integers `x` and `x + 1`
are required to belong to different blocks. -/
def nonConsecPartitionsOf (S : Finset ℕ) : Finset (Finset (Finset ℕ)) :=
  S.powerset.powerset.filter fun P ↦
    IsSetPartition S P ∧ ∀ B ∈ P, ∀ x ∈ B, x + 1 ∉ B

/-- **OEIS A261041** (primary definition):
Number of set partitions of subsets of `{1, ..., n}` where consecutive integers are required
to be in different parts. -/
def a (n : ℕ) : ℕ :=
  ∑ S ∈ (Icc 1 n).powerset, (nonConsecPartitionsOf S).card

/-- The finite set of set partitions of `{1, ..., n + 1}` satisfying Gus Wiseman's 1-gap closure
property: if `x` and `x + 2` belong to the same block, then `x + 1` also belongs to that block. -/
def wisemanPartitions (n : ℕ) : Finset (Finset (Finset ℕ)) :=
  (Icc 1 (n + 1)).powerset.powerset.filter fun P ↦
    IsSetPartition (Icc 1 (n + 1)) P ∧ ∀ B ∈ P, ∀ x ∈ B, x + 2 ∈ B → x + 1 ∈ B

/-- Number of Wiseman 1-gap-closed set partitions of `{1, ..., n + 1}`. -/
def wisemanCount (n : ℕ) : ℕ := (wisemanPartitions n).card

/-! ## 2. Kernel Sanity Checks Against Published OEIS Terms (`1, 2, 4, ...`) -/

theorem a_zero : a 0 = 1 := by decide
theorem a_one : a 1 = 2 := by decide
theorem a_two : a 2 = 4 := by decide

theorem wisemanCount_zero : wisemanCount 0 = 1 := by decide
theorem wisemanCount_one : wisemanCount 1 = 2 := by decide
theorem wisemanCount_two : wisemanCount 2 = 4 := by decide

/-! ## 3. Equivalent Flattened Form of Partial Partitions -/

/-- Families of nonempty, pairwise-disjoint subsets of `{1, ..., n}` avoiding consecutive
elements within any single block. Each such family `P` is uniquely a set partition of
`S = P.biUnion id ⊆ {1, ..., n}`. -/
def partialPartitions (n : ℕ) : Finset (Finset (Finset ℕ)) :=
  (Icc 1 n).powerset.powerset.filter fun P ↦
    (∀ B ∈ P, B.Nonempty) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (∀ B ∈ P, B ⊆ Icc 1 n) ∧
    (∀ B ∈ P, ∀ x ∈ B, x + 1 ∉ B)

lemma mem_nonConsecPartitionsOf {S : Finset ℕ} {P : Finset (Finset ℕ)} :
    P ∈ nonConsecPartitionsOf S ↔
      IsSetPartition S P ∧ ∀ B ∈ P, ∀ x ∈ B, x + 1 ∉ B := by
  simp only [nonConsecPartitionsOf, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨⟨_, _, hU⟩, _⟩ B hB
  rw [← hU]
  exact mem_powerset.mpr (subset_biUnion_of_mem id hB)

lemma mem_partialPartitions {n : ℕ} {P : Finset (Finset ℕ)} :
    P ∈ partialPartitions n ↔
      (∀ B ∈ P, B.Nonempty) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      (∀ B ∈ P, B ⊆ Icc 1 n) ∧
      (∀ B ∈ P, ∀ x ∈ B, x + 1 ∉ B) := by
  simp only [partialPartitions, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, _, hSub, _⟩ B hB
  exact mem_powerset.mpr (hSub B hB)

lemma mem_wisemanPartitions {n : ℕ} {P : Finset (Finset ℕ)} :
    P ∈ wisemanPartitions n ↔
      IsSetPartition (Icc 1 (n + 1)) P ∧ ∀ B ∈ P, ∀ x ∈ B, x + 2 ∈ B → x + 1 ∈ B := by
  simp only [wisemanPartitions, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨⟨_, _, hU⟩, _⟩ B hB
  rw [← hU]
  exact mem_powerset.mpr (subset_biUnion_of_mem id hB)

lemma partialPartitions_eq_biUnion (n : ℕ) :
    partialPartitions n = (Icc 1 n).powerset.biUnion nonConsecPartitionsOf := by
  ext P
  simp only [mem_partialPartitions, mem_biUnion, mem_powerset, mem_nonConsecPartitionsOf,
    IsSetPartition]
  constructor
  · rintro ⟨hNe, hDisj, hSub, hNC⟩
    refine ⟨P.biUnion id, ?_, ⟨hNe, hDisj, rfl⟩, hNC⟩
    exact biUnion_subset.mpr hSub
  · rintro ⟨S, hS, ⟨hNe, hDisj, hU⟩, hNC⟩
    refine ⟨hNe, hDisj, ?_, hNC⟩
    intro B hB
    exact (subset_biUnion_of_mem id hB).trans (hU.trans_subset hS)

lemma a_eq_card_partialPartitions (n : ℕ) : a n = (partialPartitions n).card := by
  rw [partialPartitions_eq_biUnion, card_biUnion, a]
  intro S₁ _ S₂ _ hne
  change Disjoint (nonConsecPartitionsOf S₁) (nonConsecPartitionsOf S₂)
  rw [disjoint_left]
  intro P hP₁ hP₂
  rw [mem_nonConsecPartitionsOf] at hP₁ hP₂
  exact hne (hP₁.1.2.2.symm.trans hP₂.1.2.2)

/-! ## 4. Generic Block-Insertion and Element-Restriction Combinatorics -/

/-- Insert a fresh element `m` into an existing block `B ∈ P`. -/
def insertElem (m : ℕ) (P : Finset (Finset ℕ)) (B : Finset ℕ) : Finset (Finset ℕ) :=
  insert (insert m B) (P.erase B)

/-- Restrict a family of blocks `Q` by removing element `m` from every block and discarding
empty blocks. -/
def restrict (m : ℕ) (Q : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (Q.image (fun B ↦ B.erase m)).filter Finset.Nonempty

section BlockHelpers

lemma erase_eq_self_of_forall_notMem {m : ℕ} {P : Finset (Finset ℕ)}
    (hm : ∀ B ∈ P, m ∉ B) (hNe : ∀ B ∈ P, B.Nonempty) :
    restrict m P = P := by
  ext B
  simp only [restrict, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨D, hD, rfl⟩, _⟩
    rwa [erase_eq_of_notMem (hm D hD)]
  · intro hB
    exact ⟨⟨B, hB, erase_eq_of_notMem (hm B hB)⟩, hNe B hB⟩

lemma restrict_insert_singleton {m : ℕ} {P : Finset (Finset ℕ)}
    (hm : ∀ B ∈ P, m ∉ B) (hNe : ∀ B ∈ P, B.Nonempty) :
    restrict m (insert {m} P) = P := by
  ext B
  simp only [restrict, mem_filter, mem_image, mem_insert]
  constructor
  · rintro ⟨⟨D, rfl | hD, rfl⟩, hBne⟩
    · simp at hBne
    · rwa [erase_eq_of_notMem (hm D hD)]
  · intro hB
    exact ⟨⟨B, Or.inr hB, erase_eq_of_notMem (hm B hB)⟩, hNe B hB⟩

lemma singleton_notMem_of_forall_notMem {m : ℕ} {P : Finset (Finset ℕ)}
    (hm : ∀ B ∈ P, m ∉ B) : {m} ∉ P := by
  intro hmem
  exact hm {m} hmem (mem_singleton_self m)

lemma insert_m_notMem_erase {m : ℕ} {P : Finset (Finset ℕ)} {B : Finset ℕ}
    (hm : ∀ D ∈ P, m ∉ D) : insert m B ∉ P.erase B := by
  intro hmem
  exact hm (insert m B) (mem_of_mem_erase hmem) (mem_insert_self m B)

lemma card_insertElem {m : ℕ} {P : Finset (Finset ℕ)} {B : Finset ℕ}
    (hB : B ∈ P) (hm : ∀ D ∈ P, m ∉ D) :
    (insertElem m P B).card = P.card := by
  unfold insertElem
  rw [card_insert_of_notMem (insert_m_notMem_erase hm), card_erase_of_mem hB]
  exact Nat.succ_pred_eq_of_pos (card_pos.mpr ⟨B, hB⟩)

lemma restrict_insertElem {m : ℕ} {P : Finset (Finset ℕ)} {B : Finset ℕ}
    (hB : B ∈ P) (hm : ∀ D ∈ P, m ∉ D) (hNe : ∀ D ∈ P, D.Nonempty) :
    restrict m (insertElem m P B) = P := by
  ext X
  simp only [restrict, insertElem, mem_filter, mem_image, mem_insert, mem_erase]
  constructor
  · rintro ⟨⟨D, rfl | ⟨_, hDP⟩, rfl⟩, _⟩
    · rwa [erase_insert (hm B hB)]
    · rwa [erase_eq_of_notMem (hm D hDP)]
  · intro hX
    by_cases hXB : X = B
    · subst hXB
      exact ⟨⟨insert m X, Or.inl rfl, erase_insert (hm X hX)⟩, hNe X hX⟩
    · exact ⟨⟨X, Or.inr ⟨hXB, hX⟩, erase_eq_of_notMem (hm X hX)⟩, hNe X hX⟩

lemma singleton_notMem_insertElem {m : ℕ} {P : Finset (Finset ℕ)} {B : Finset ℕ}
    (hB : B ∈ P) (hm : ∀ D ∈ P, m ∉ D) (hNe : ∀ D ∈ P, D.Nonempty) :
    {m} ∉ insertElem m P B := by
  simp only [insertElem, mem_insert, mem_erase]
  rintro (heq | ⟨_, hmem⟩)
  · obtain ⟨x, hx⟩ := hNe B hB
    have hxm : x ∈ ({m} : Finset ℕ) := by
      rw [heq]
      exact mem_insert_of_mem hx
    rw [mem_singleton] at hxm
    subst hxm
    exact hm B hB hx
  · exact hm {m} hmem (mem_singleton_self m)

lemma insertElem_injOn {m : ℕ} {P : Finset (Finset ℕ)} (hm : ∀ D ∈ P, m ∉ D)
    {B₁ B₂ : Finset ℕ} (hB₁ : B₁ ∈ P) (hB₂ : B₂ ∈ P)
    (heq : insertElem m P B₁ = insertElem m P B₂) : B₁ = B₂ := by
  have hmem : insert m B₁ ∈ insertElem m P B₂ := by
    rw [← heq]
    exact mem_insert_self _ _
  simp only [insertElem, mem_insert, mem_erase] at hmem
  rcases hmem with h | ⟨_, hDP⟩
  · have h1 := congrArg (fun S ↦ S.erase m) h
    simpa [erase_insert (hm B₁ hB₁), erase_insert (hm B₂ hB₂)] using h1
  · exact False.elim (hm (insert m B₁) hDP (mem_insert_self m B₁))

lemma mem_block_unique {P : Finset (Finset ℕ)}
    (hDisj : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {B₁ B₂ : Finset ℕ} {x : ℕ} (hB₁ : B₁ ∈ P) (hB₂ : B₂ ∈ P)
    (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) : B₁ = B₂ := by
  by_contra hne
  exact disjoint_left.mp (hDisj B₁ hB₁ B₂ hB₂ hne) hx₁ hx₂

lemma restrict_pairwiseDisjoint {m : ℕ} {Q : Finset (Finset ℕ)}
    (hDisj : ∀ B₁ ∈ Q, ∀ B₂ ∈ Q, B₁ ≠ B₂ → Disjoint B₁ B₂) :
    ∀ D₁ ∈ restrict m Q, ∀ D₂ ∈ restrict m Q, D₁ ≠ D₂ → Disjoint D₁ D₂ := by
  intro D₁ hD₁ D₂ hD₂ hne
  simp only [restrict, mem_filter, mem_image] at hD₁ hD₂
  rcases hD₁ with ⟨⟨B₁, hB₁, rfl⟩, _⟩
  rcases hD₂ with ⟨⟨B₂, hB₂, rfl⟩, _⟩
  have hBne : B₁ ≠ B₂ := by
    intro heq
    subst heq
    exact hne rfl
  exact (hDisj B₁ hB₁ B₂ hB₂ hBne).mono (erase_subset m B₁) (erase_subset m B₂)

lemma restrict_biUnion {m : ℕ} {Q : Finset (Finset ℕ)} :
    (restrict m Q).biUnion id = (Q.biUnion id).erase m := by
  ext x
  simp only [restrict, mem_biUnion, mem_filter, mem_image, id_eq, mem_erase]
  constructor
  · rintro ⟨D, ⟨⟨B, hB, rfl⟩, _⟩, hx⟩
    rw [mem_erase] at hx
    exact ⟨hx.1, B, hB, hx.2⟩
  · rintro ⟨hxm, B, hB, hxB⟩
    refine ⟨B.erase m, ⟨⟨B, hB, rfl⟩, ⟨x, mem_erase.mpr ⟨hxm, hxB⟩⟩⟩, mem_erase.mpr ⟨hxm, hxB⟩⟩

/-- Structural decomposition of `Q` around the unique block `B' ∈ Q` containing `m`:
either `B' = {m}` and `Q = insert {m} (restrict m Q)`, or `B := B'.erase m` is nonempty,
`B ∈ restrict m Q`, and `Q = insertElem m (restrict m Q) B`. -/
lemma decompose_at_elem {m : ℕ} {Q : Finset (Finset ℕ)}
    (hNe : ∀ B ∈ Q, B.Nonempty)
    (hDisj : ∀ B₁ ∈ Q, ∀ B₂ ∈ Q, B₁ ≠ B₂ → Disjoint B₁ B₂)
    {B' : Finset ℕ} (hB' : B' ∈ Q) (hmB' : m ∈ B') :
    (B' = {m} ∧ restrict m Q = Q.erase {m} ∧ Q = insert {m} (restrict m Q)) ∨
    ((B'.erase m).Nonempty ∧ B'.erase m ∈ restrict m Q ∧ {m} ∉ Q ∧
      Q = insertElem m (restrict m Q) (B'.erase m)) := by
  have hm_other : ∀ D ∈ Q, D ≠ B' → m ∉ D := by
    intro D hD hne hmD
    exact hne (mem_block_unique hDisj hD hB' hmD hmB')
  by_cases hSing : (B'.erase m).Nonempty
  · right
    have hBinP : B'.erase m ∈ restrict m Q := by
      simp only [restrict, mem_filter, mem_image]
      exact ⟨⟨B', hB', rfl⟩, hSing⟩
    have hNotSing : {m} ∉ Q := by
      intro hmem
      have heq := mem_block_unique hDisj hmem hB' (mem_singleton_self m) hmB'
      rw [← heq] at hSing
      simp at hSing
    have hEraseEq : (restrict m Q).erase (B'.erase m) = Q.erase B' := by
      ext D
      simp only [mem_erase, restrict, mem_filter, mem_image]
      constructor
      · rintro ⟨hDne, ⟨E, hE, rfl⟩, _⟩
        have hEne : E ≠ B' := fun h ↦ hDne (by rw [h])
        rw [erase_eq_of_notMem (hm_other E hE hEne)]
        exact ⟨hEne, hE⟩
      · rintro ⟨hDne, hDQ⟩
        have hmD : m ∉ D := hm_other D hDQ hDne
        refine ⟨?_, ⟨D, hDQ, erase_eq_of_notMem hmD⟩, hNe D hDQ⟩
        intro hEq
        apply hDne
        have hSub : D ⊆ B' := by
          rw [hEq]
          exact erase_subset m B'
        obtain ⟨x, hx⟩ := hNe D hDQ
        exact mem_block_unique hDisj hDQ hB' hx (hSub hx)
    refine ⟨hSing, hBinP, hNotSing, ?_⟩
    unfold insertElem
    rw [insert_erase hmB', hEraseEq, insert_erase hB']
  · left
    rw [not_nonempty_iff_eq_empty] at hSing
    have hB'eq : B' = {m} := by
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        by_contra hxm
        have : x ∈ B'.erase m := mem_erase.mpr ⟨hxm, hx⟩
        rw [hSing] at this
        exact notMem_empty x this
      · rintro rfl
        exact hmB'
    subst hB'eq
    have hRestr : restrict m Q = Q.erase {m} := by
      ext D
      simp only [restrict, mem_filter, mem_image, mem_erase]
      constructor
      · rintro ⟨⟨E, hE, rfl⟩, hEne⟩
        have hESing : E ≠ {m} := by
          intro h
          subst h
          simp at hEne
        rw [erase_eq_of_notMem (hm_other E hE hESing)]
        exact ⟨hESing, hE⟩
      · rintro ⟨hDSing, hDQ⟩
        exact ⟨⟨D, hDQ, erase_eq_of_notMem (hm_other D hDQ hDSing)⟩, hNe D hDQ⟩
    exact ⟨rfl, hRestr, by rw [hRestr, insert_erase hB']⟩

end BlockHelpers

/-! ## 5. Refined State Spaces and Exact Recurrence `dp` -/

/-- Explicit recurrence counting both refined state spaces `(n, k, b)`. -/
def dp : ℕ → ℕ → Bool → ℕ
  | 0, 0, false => 1
  | 0, _, _ => 0
  | n + 1, k, false => dp n k false + dp n k true
  | _ + 1, 0, true => 0
  | n + 1, k + 1, true =>
      dp n k false + dp n k true + (k + 1) * dp n (k + 1) false + k * dp n (k + 1) true

/-- Refined LHS state space: partial non-consecutive partitions of `{1, ..., n}` with `k` blocks
and boolean indicator `b = (∃ B ∈ P, n ∈ B)`. -/
def stateL (n k : ℕ) (b : Bool) : Finset (Finset (Finset ℕ)) :=
  (partialPartitions n).filter fun P ↦ P.card = k ∧ decide (∃ B ∈ P, n ∈ B) = b

/-- Refined RHS state space: Wiseman partitions of `{1, ..., n + 1}` with `k + 1` blocks
and boolean indicator `b = (∃ C ∈ P, n ∈ C ∧ n + 1 ∉ C)`. -/
def stateR (n k : ℕ) (b : Bool) : Finset (Finset (Finset ℕ)) :=
  (wisemanPartitions n).filter fun P ↦ P.card = k + 1 ∧ decide (∃ C ∈ P, n ∈ C ∧ n + 1 ∉ C) = b

lemma disjoint_stateL_bool (n k : ℕ) : Disjoint (stateL n k false) (stateL n k true) := by
  rw [disjoint_left]
  intro P h₁ h₂
  simp only [stateL, mem_filter] at h₁ h₂
  exact Bool.false_ne_true (h₁.2.2.symm.trans h₂.2.2)

lemma disjoint_stateR_bool (n k : ℕ) : Disjoint (stateR n k false) (stateR n k true) := by
  rw [disjoint_left]
  intro P h₁ h₂
  simp only [stateR, mem_filter] at h₁ h₂
  exact Bool.false_ne_true (h₁.2.2.symm.trans h₂.2.2)

lemma stateL_union_bool (n k : ℕ) :
    stateL n k false ∪ stateL n k true = (partialPartitions n).filter (fun P ↦ P.card = k) := by
  ext P
  simp only [mem_union, stateL, mem_filter]
  cases decide (∃ B ∈ P, n ∈ B) <;> simp

lemma stateR_union_bool (n k : ℕ) :
    stateR n k false ∪ stateR n k true = (wisemanPartitions n).filter (fun P ↦ P.card = k + 1) := by
  ext P
  simp only [mem_union, stateR, mem_filter]
  cases decide (∃ C ∈ P, n ∈ C ∧ n + 1 ∉ C) <;> simp

/-! ## 6. LHS Proof: `(stateL n k b).card = dp n k b` -/

lemma forall_notMem_succ_of_partial {n : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ partialPartitions n) : ∀ B ∈ P, n + 1 ∉ B := by
  rw [mem_partialPartitions] at hP
  intro B hB hm
  have hle := (mem_Icc.mp (hP.2.2.1 B hB hm)).2
  omega

lemma card_stateL_zero (k : ℕ) (b : Bool) : (stateL 0 k b).card = dp 0 k b := by
  rcases k with _ | k
  · rcases b with _ | _
    · decide
    · decide
  · have hEmpty : stateL 0 (k + 1) b = ∅ := by
      ext P
      simp only [stateL, mem_filter, mem_partialPartitions, notMem_empty, iff_false]
      rintro ⟨⟨hNe, _, hSub, _⟩, hCard, _⟩
      obtain ⟨B, hB⟩ := card_pos.mp (by omega : 0 < P.card)
      obtain ⟨x, hx⟩ := hNe B hB
      have := hSub B hB hx
      simp at this
    rw [hEmpty, card_empty]
    cases b <;> rfl

lemma stateL_succ_false (n k : ℕ) :
    stateL (n + 1) k false = stateL n k false ∪ stateL n k true := by
  rw [stateL_union_bool]
  ext Q
  simp only [stateL, mem_filter, mem_partialPartitions, decide_eq_false_iff_not, not_exists,
    not_and]
  constructor
  · rintro ⟨⟨hNe, hDisj, hSub, hNC⟩, hCard, hNotMem⟩
    refine ⟨⟨hNe, hDisj, ?_, hNC⟩, hCard⟩
    intro B hB x hx
    have hx1 := mem_Icc.mp (hSub B hB hx)
    have hxn : x ≠ n + 1 := fun h ↦ hNotMem B hB (h ▸ hx)
    exact mem_Icc.mpr ⟨hx1.1, by omega⟩
  · rintro ⟨⟨hNe, hDisj, hSub, hNC⟩, hCard⟩
    refine ⟨⟨hNe, hDisj, ?_, hNC⟩, hCard, ?_⟩
    · intro B hB x hx
      have hx1 := mem_Icc.mp (hSub B hB hx)
      exact mem_Icc.mpr ⟨hx1.1, by omega⟩
    · intro B hB hm
      have hx1 := mem_Icc.mp (hSub B hB hm)
      omega

lemma stateL_succ_zero_true (n : ℕ) : stateL (n + 1) 0 true = ∅ := by
  ext Q
  simp only [stateL, mem_filter, card_eq_zero, decide_eq_true_eq, notMem_empty, iff_false]
  rintro ⟨_, rfl, B, hB, _⟩
  exact notMem_empty B hB

lemma insert_singleton_mem_stateL {n k : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ partialPartitions n) (hCard : P.card = k) :
    insert {n + 1} P ∈ (stateL (n + 1) (k + 1) true).filter (fun Q ↦ {n + 1} ∈ Q) := by
  have hm := forall_notMem_succ_of_partial hP
  rw [mem_partialPartitions] at hP
  rcases hP with ⟨hNe, hDisj, hSub, hNC⟩
  simp only [mem_filter, stateL, mem_partialPartitions, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨{n + 1}, mem_insert_self _ _, mem_singleton_self _⟩⟩,
    mem_insert_self _ _⟩
  · intro B hB
    rcases mem_insert.mp hB with rfl | hBP
    · exact singleton_nonempty _
    · exact hNe B hBP
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases mem_insert.mp hB₁ with rfl | h₁ <;> rcases mem_insert.mp hB₂ with rfl | h₂
    · exact False.elim (hne rfl)
    · exact disjoint_singleton_left.mpr (hm B₂ h₂)
    · exact disjoint_singleton_right.mpr (hm B₁ h₁)
    · exact hDisj B₁ h₁ B₂ h₂ hne
  · intro B hB x hx
    rcases mem_insert.mp hB with rfl | hBP
    · rw [mem_singleton] at hx
      subst hx
      exact mem_Icc.mpr ⟨by omega, le_rfl⟩
    · have hx1 := mem_Icc.mp (hSub B hBP hx)
      exact mem_Icc.mpr ⟨hx1.1, by omega⟩
  · intro B hB x hx
    rcases mem_insert.mp hB with rfl | hBP
    · rw [mem_singleton] at hx
      subst hx
      simp
    · exact hNC B hBP x hx
  · rw [card_insert_of_notMem (singleton_notMem_of_forall_notMem hm), hCard]

lemma insertElem_mem_stateL {n k : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ partialPartitions n) (hCard : P.card = k + 1)
    {B : Finset ℕ} (hB : B ∈ P) (hnB : n ∉ B) :
    insertElem (n + 1) P B ∈ (stateL (n + 1) (k + 1) true).filter (fun Q ↦ {n + 1} ∉ Q) := by
  have hm := forall_notMem_succ_of_partial hP
  have hP' := hP
  rw [mem_partialPartitions] at hP'
  rcases hP' with ⟨hNe, hDisj, hSub, hNC⟩
  simp only [mem_filter, stateL, mem_partialPartitions, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨insert (n + 1) B, mem_insert_self _ _, mem_insert_self _ _⟩⟩,
    singleton_notMem_insertElem hB hm hNe⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hDE
    · exact insert_nonempty _ _
    · exact hNe D (mem_of_mem_erase hDE)
  · intro D₁ hD₁ D₂ hD₂ hne
    rcases mem_insert.mp hD₁ with rfl | h₁ <;> rcases mem_insert.mp hD₂ with rfl | h₂
    · exact False.elim (hne rfl)
    · rw [mem_erase] at h₂
      exact disjoint_insert_left.mpr ⟨hm D₂ h₂.2, hDisj B hB D₂ h₂.2 (Ne.symm h₂.1)⟩
    · rw [mem_erase] at h₁
      exact disjoint_insert_right.mpr ⟨hm D₁ h₁.2, hDisj D₁ h₁.2 B hB h₁.1⟩
    · exact hDisj D₁ (mem_of_mem_erase h₁) D₂ (mem_of_mem_erase h₂) hne
  · intro D hD x hx
    rcases mem_insert.mp hD with rfl | hDE
    · rcases mem_insert.mp hx with rfl | hxB
      · exact mem_Icc.mpr ⟨by omega, le_rfl⟩
      · have hx1 := mem_Icc.mp (hSub B hB hxB)
        exact mem_Icc.mpr ⟨hx1.1, by omega⟩
    · have hx1 := mem_Icc.mp (hSub D (mem_of_mem_erase hDE) hx)
      exact mem_Icc.mpr ⟨hx1.1, by omega⟩
  · intro D hD x hx
    rcases mem_insert.mp hD with rfl | hDE
    · rcases mem_insert.mp hx with rfl | hxB
      · intro hcontr
        rcases mem_insert.mp hcontr with h1 | h2
        · omega
        · have hx1 := mem_Icc.mp (hSub B hB h2)
          omega
      · intro hcontr
        rcases mem_insert.mp hcontr with h1 | h2
        · have hxn : x = n := by omega
          subst hxn
          exact hnB hxB
        · exact hNC B hB x hxB h2
    · exact hNC D (mem_of_mem_erase hDE) x hx
  · rw [card_insertElem hB hm, hCard]

lemma restrict_mem_partialPartitions {n : ℕ} {Q : Finset (Finset ℕ)}
    (hQ : Q ∈ partialPartitions (n + 1)) : restrict (n + 1) Q ∈ partialPartitions n := by
  rw [mem_partialPartitions] at hQ ⊢
  rcases hQ with ⟨_, hDisj, hSub, hNC⟩
  refine ⟨?_, restrict_pairwiseDisjoint hDisj, ?_, ?_⟩
  · intro D hD
    exact (mem_filter.mp hD).2
  · intro D hD x hx
    simp only [restrict, mem_filter, mem_image] at hD
    rcases hD with ⟨⟨B, hB, rfl⟩, _⟩
    rw [mem_erase] at hx
    have hx1 := mem_Icc.mp (hSub B hB hx.2)
    exact mem_Icc.mpr ⟨hx1.1, by omega⟩
  · intro D hD x hx hx1
    simp only [restrict, mem_filter, mem_image] at hD
    rcases hD with ⟨⟨B, hB, rfl⟩, _⟩
    rw [mem_erase] at hx hx1
    exact hNC B hB x hx.2 hx1.2

lemma card_filter_notMem_stateL {n k : ℕ} {b : Bool} {P : Finset (Finset ℕ)}
    (hP : P ∈ stateL n (k + 1) b) :
    (P.filter (fun B ↦ n ∉ B)).card = if b then k else k + 1 := by
  simp only [stateL, mem_filter, mem_partialPartitions] at hP
  rcases hP with ⟨⟨_, hDisj, _, _⟩, hCard, hb⟩
  rcases b with _ | _
  · simp only [decide_eq_false_iff_not, not_exists, not_and] at hb
    have hEq : P.filter (fun B ↦ n ∉ B) = P := filter_eq_self.mpr hb
    simp [hEq, hCard]
  · simp only [decide_eq_true_eq] at hb
    rcases hb with ⟨B₀, hB₀, hnB₀⟩
    have hEq : P.filter (fun B ↦ n ∉ B) = P.erase B₀ := by
      ext B
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hBP, hnB⟩
        exact ⟨fun h ↦ hnB (h ▸ hnB₀), hBP⟩
      · rintro ⟨hne, hBP⟩
        exact ⟨hBP, fun hnB ↦ hne (mem_block_unique hDisj hBP hB₀ hnB hnB₀)⟩
    rw [hEq, card_erase_of_mem hB₀, hCard]
    simp

theorem card_stateL_eq_dp : ∀ (n k : ℕ) (b : Bool), (stateL n k b).card = dp n k b
  | 0, k, b => card_stateL_zero k b
  | n + 1, k, false => by
      rw [stateL_succ_false, card_union_of_disjoint (disjoint_stateL_bool n k),
        card_stateL_eq_dp n k false, card_stateL_eq_dp n k true]
      rfl
  | n + 1, 0, true => by
      rw [stateL_succ_zero_true, card_empty]
      rfl
  | n + 1, k + 1, true => by
      have hSplit := (card_filter_add_card_filter_not
        (s := stateL (n + 1) (k + 1) true) (p := fun Q ↦ {n + 1} ∈ Q)).symm
      rw [hSplit]
      -- Part 1: `{n + 1} ∈ Q`
      have hPart1 : ((stateL (n + 1) (k + 1) true).filter (fun Q ↦ {n + 1} ∈ Q)) =
          (stateL n k false ∪ stateL n k true).image (fun P ↦ insert {n + 1} P) := by
        rw [stateL_union_bool]
        ext Q
        simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨hQstate, hSingQ⟩
          have hQpart : Q ∈ partialPartitions (n + 1) := (mem_filter.mp hQstate).1
          have hQcard : Q.card = k + 1 := (mem_filter.mp hQstate).2.1
          have hQ' := (mem_partialPartitions.mp hQpart)
          rcases decompose_at_elem hQ'.1 hQ'.2.1 hSingQ (mem_singleton_self _) with
            ⟨_, hRestr, hQeq⟩ | ⟨hContr, _⟩
          · refine ⟨restrict (n + 1) Q, ⟨restrict_mem_partialPartitions hQpart, ?_⟩, hQeq.symm⟩
            rw [hRestr, card_erase_of_mem hSingQ, hQcard]
            simp
          · simp at hContr
        · rintro ⟨P, ⟨hP, hCard⟩, rfl⟩
          exact mem_filter.mp (insert_singleton_mem_stateL hP hCard)
      have hCard1 : ((stateL (n + 1) (k + 1) true).filter (fun Q ↦ {n + 1} ∈ Q)).card =
          dp n k false + dp n k true := by
        rw [hPart1, card_image_of_injOn]
        · rw [card_union_of_disjoint (disjoint_stateL_bool n k),
            card_stateL_eq_dp n k false, card_stateL_eq_dp n k true]
        · intro P₁ hP₁ P₂ hP₂ heq
          rw [stateL_union_bool] at hP₁ hP₂
          have h₁ := mem_filter.mp hP₁ |>.1
          have h₂ := mem_filter.mp hP₂ |>.1
          have hr := congrArg (restrict (n + 1)) heq
          rwa [restrict_insert_singleton (forall_notMem_succ_of_partial h₁)
              (mem_partialPartitions.mp h₁).1,
            restrict_insert_singleton (forall_notMem_succ_of_partial h₂)
              (mem_partialPartitions.mp h₂).1] at hr
      -- Part 2: `{n + 1} ∉ Q`
      let fiberL (P : Finset (Finset ℕ)) : Finset (Finset (Finset ℕ)) :=
        (P.filter (fun B ↦ n ∉ B)).image (fun B ↦ insertElem (n + 1) P B)
      have hPart2 : ((stateL (n + 1) (k + 1) true).filter (fun Q ↦ {n + 1} ∉ Q)) =
          (stateL n (k + 1) false ∪ stateL n (k + 1) true).biUnion fiberL := by
        rw [stateL_union_bool]
        ext Q
        simp only [mem_biUnion, fiberL, mem_image, mem_filter]
        constructor
        · rintro ⟨hQstate, hNotSing⟩
          simp only [stateL, mem_filter, decide_eq_true_eq] at hQstate
          rcases hQstate with ⟨hQpart, hQcard, B', hB', hmB'⟩
          have hQ' := mem_partialPartitions.mp hQpart
          rcases decompose_at_elem hQ'.1 hQ'.2.1 hB' hmB' with
            ⟨rfl, _⟩ | ⟨_, hBinP, _, hQeq⟩
          · exact False.elim (hNotSing hB')
          · have hPpart := restrict_mem_partialPartitions hQpart
            have hmP := forall_notMem_succ_of_partial hPpart
            have hPcard : (restrict (n + 1) Q).card = k + 1 := by
              have hc := card_insertElem hBinP hmP
              rw [← hQeq, hQcard] at hc
              exact hc.symm
            have hnB : n ∉ B'.erase (n + 1) := by
              intro hn
              exact hQ'.2.2.2 B' hB' n (mem_erase.mp hn).2 hmB'
            exact ⟨restrict (n + 1) Q, ⟨hPpart, hPcard⟩, B'.erase (n + 1),
              ⟨hBinP, hnB⟩, hQeq.symm⟩
        · rintro ⟨P, ⟨hP, hCard⟩, B, ⟨hBP, hnB⟩, rfl⟩
          exact mem_filter.mp (insertElem_mem_stateL hP hCard hBP hnB)
      have hDisjFiber : ∀ P₁ ∈ stateL n (k + 1) false ∪ stateL n (k + 1) true,
          ∀ P₂ ∈ stateL n (k + 1) false ∪ stateL n (k + 1) true,
          P₁ ≠ P₂ → Disjoint (fiberL P₁) (fiberL P₂) := by
        intro P₁ hP₁ P₂ hP₂ hne
        rw [stateL_union_bool] at hP₁ hP₂
        have h₁ := (mem_filter.mp hP₁).1
        have h₂ := (mem_filter.mp hP₂).1
        rw [disjoint_left]
        intro Q hQ₁ hQ₂
        simp only [fiberL, mem_image, mem_filter] at hQ₁ hQ₂
        rcases hQ₁ with ⟨B₁, ⟨hB₁, _⟩, rfl⟩
        rcases hQ₂ with ⟨B₂, ⟨hB₂, _⟩, heq⟩
        have hr := congrArg (restrict (n + 1)) heq
        rw [restrict_insertElem hB₁ (forall_notMem_succ_of_partial h₁)
            (mem_partialPartitions.mp h₁).1,
          restrict_insertElem hB₂ (forall_notMem_succ_of_partial h₂)
            (mem_partialPartitions.mp h₂).1] at hr
        exact hne hr.symm
      have hCardFiber : ∀ b : Bool, ∀ P ∈ stateL n (k + 1) b,
          (fiberL P).card = if b then k else k + 1 := by
        intro b P hP
        have hPpart : P ∈ partialPartitions n := (mem_filter.mp hP).1
        simp only [fiberL]
        rw [card_image_of_injOn]
        · exact card_filter_notMem_stateL hP
        · intro B₁ hB₁ B₂ hB₂ heq
          exact insertElem_injOn (forall_notMem_succ_of_partial hPpart)
            (mem_filter.mp hB₁).1 (mem_filter.mp hB₂).1 heq
      have hCard2 : ((stateL (n + 1) (k + 1) true).filter (fun Q ↦ {n + 1} ∉ Q)).card =
          (k + 1) * dp n (k + 1) false + k * dp n (k + 1) true := by
        rw [hPart2, card_biUnion hDisjFiber,
          sum_union (disjoint_stateL_bool n (k + 1)),
          sum_congr rfl (fun P hP ↦ hCardFiber false P hP),
          sum_congr rfl (fun P hP ↦ hCardFiber true P hP)]
        simp only [Bool.false_eq_true, ↓reduceIte, sum_const, smul_eq_mul,
          card_stateL_eq_dp n (k + 1) false, card_stateL_eq_dp n (k + 1) true]
        ring
      rw [hCard1, hCard2]
      simp only [dp]
      ring

/-! ## 7. RHS Proof: `(stateR n k b).card = dp n k b` -/

lemma forall_notMem_succ2_of_wiseman {n : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ wisemanPartitions n) : ∀ C ∈ P, n + 2 ∉ C := by
  rw [mem_wisemanPartitions] at hP
  intro C hC hm
  have hSub : C ⊆ Icc 1 (n + 1) := by
    rw [← hP.1.2.2]
    exact subset_biUnion_of_mem id hC
  have := (mem_Icc.mp (hSub hm)).2
  omega

lemma exists_block_mem_of_wiseman {n : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ wisemanPartitions n) {x : ℕ} (hx : x ∈ Icc 1 (n + 1)) :
    ∃ C ∈ P, x ∈ C := by
  rw [mem_wisemanPartitions] at hP
  rw [← hP.1.2.2, mem_biUnion] at hx
  rcases hx with ⟨C, hC, hxC⟩
  exact ⟨C, hC, hxC⟩

/-- The unique block of `P` containing `x` (computed canonically without choice). -/
def blockOf (x : ℕ) (P : Finset (Finset ℕ)) : Finset ℕ :=
  (P.filter (fun C ↦ x ∈ C)).biUnion id

lemma blockOf_spec {n : ℕ} {P : Finset (Finset ℕ)} (hP : P ∈ wisemanPartitions n)
    {x : ℕ} (hx : x ∈ Icc 1 (n + 1)) :
    blockOf x P ∈ P ∧ x ∈ blockOf x P ∧ ∀ C ∈ P, x ∈ C → C = blockOf x P := by
  obtain ⟨C₀, hC₀, hx₀⟩ := exists_block_mem_of_wiseman hP hx
  have hDisj := (mem_wisemanPartitions.mp hP).1.2.1
  have hFilt : P.filter (fun C ↦ x ∈ C) = {C₀} := by
    ext C
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hC, hxC⟩
      exact mem_block_unique hDisj hC hC₀ hxC hx₀
    · rintro rfl
      exact ⟨hC₀, hx₀⟩
  have hEq : blockOf x P = C₀ := by
    simp [blockOf, hFilt]
  rw [hEq]
  exact ⟨hC₀, hx₀, fun C hC hxC ↦ mem_block_unique hDisj hC hC₀ hxC hx₀⟩

lemma card_stateR_zero (k : ℕ) (b : Bool) : (stateR 0 k b).card = dp 0 k b := by
  rcases k with _ | k
  · rcases b with _ | _
    · decide
    · decide
  · have hEmpty : stateR 0 (k + 1) b = ∅ := by
      ext P
      simp only [stateR, mem_filter, mem_wisemanPartitions, IsSetPartition,
        notMem_empty, iff_false]
      rintro ⟨⟨⟨hNe, hDisj, hU⟩, _⟩, hCard, _⟩
      have hSub1 : ∀ C ∈ P, C = {1} := by
        intro C hC
        obtain ⟨x, hx⟩ := hNe C hC
        ext y
        simp only [mem_singleton]
        constructor
        · intro hy
          have hyI : y ∈ Icc 1 1 := by
            rw [← hU]
            exact mem_biUnion.mpr ⟨C, hC, hy⟩
          have := mem_Icc.mp hyI
          omega
        · rintro rfl
          have hxI : x ∈ Icc 1 1 := by
            rw [← hU]
            exact mem_biUnion.mpr ⟨C, hC, hx⟩
          have hxeq : x = 1 := by
            have := mem_Icc.mp hxI
            omega
          rwa [← hxeq]
      have hCardLe : P.card ≤ ({({1} : Finset ℕ)} : Finset (Finset ℕ)).card :=
        card_le_card (fun C hC ↦ mem_singleton.mpr (hSub1 C hC))
      simp at hCardLe
      omega
    rw [hEmpty, card_empty]
    cases b <;> rfl

lemma restrict_mem_wisemanPartitions {n : ℕ} {Q : Finset (Finset ℕ)}
    (hQ : Q ∈ wisemanPartitions (n + 1)) : restrict (n + 2) Q ∈ wisemanPartitions n := by
  rw [mem_wisemanPartitions] at hQ ⊢
  rcases hQ with ⟨⟨_, hDisj, hU⟩, hW⟩
  refine ⟨⟨?_, restrict_pairwiseDisjoint hDisj, ?_⟩, ?_⟩
  · intro D hD
    exact (mem_filter.mp hD).2
  · rw [restrict_biUnion, hU]
    ext x
    simp only [mem_erase, mem_Icc]
    omega
  · intro D hD x hx hx2
    simp only [restrict, mem_filter, mem_image] at hD
    rcases hD with ⟨⟨C, hC, rfl⟩, _⟩
    rw [mem_erase] at hx hx2 ⊢
    have hx2I : x + 2 ∈ Icc 1 (n + 2) := by
      rw [← hU]
      exact mem_biUnion.mpr ⟨C, hC, hx2.2⟩
    have hx2le := (mem_Icc.mp hx2I).2
    exact ⟨by omega, hW C hC x hx.2 hx2.2⟩

lemma stateR_succ_zero_true (n : ℕ) : stateR (n + 1) 0 true = ∅ := by
  ext Q
  simp only [stateR, mem_filter, zero_add, decide_eq_true_eq, notMem_empty, iff_false]
  rintro ⟨hQ, hCard, C, hC, _, hn2⟩
  have hU := (mem_wisemanPartitions.mp hQ).1.2.2
  obtain ⟨C₂, hC₂, hm₂⟩ := exists_block_mem_of_wiseman hQ (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  obtain ⟨D, rfl⟩ := card_eq_one.mp hCard
  rw [mem_singleton] at hC hC₂
  subst hC hC₂
  exact hn2 hm₂

lemma insertElem_blockOf_mem_stateR_false {n k : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ wisemanPartitions n) (hCard : P.card = k + 1) :
    insertElem (n + 2) P (blockOf (n + 1) P) ∈ stateR (n + 1) k false := by
  have hm := forall_notMem_succ2_of_wiseman hP
  obtain ⟨hC₀, hn1C₀, _⟩ := blockOf_spec hP (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rcases mem_wisemanPartitions.mp hP with ⟨⟨hNe, hDisj, hU⟩, hW⟩
  simp only [stateR, mem_filter, mem_wisemanPartitions, IsSetPartition,
    decide_eq_false_iff_not, not_exists, not_and]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hDE
    · exact insert_nonempty _ _
    · exact hNe D (mem_of_mem_erase hDE)
  · intro D₁ hD₁ D₂ hD₂ hne
    rcases mem_insert.mp hD₁ with rfl | h₁ <;> rcases mem_insert.mp hD₂ with rfl | h₂
    · exact False.elim (hne rfl)
    · rw [mem_erase] at h₂
      exact disjoint_insert_left.mpr ⟨hm D₂ h₂.2, hDisj _ hC₀ D₂ h₂.2 (Ne.symm h₂.1)⟩
    · rw [mem_erase] at h₁
      exact disjoint_insert_right.mpr ⟨hm D₁ h₁.2, hDisj D₁ h₁.2 _ hC₀ h₁.1⟩
    · exact hDisj D₁ (mem_of_mem_erase h₁) D₂ (mem_of_mem_erase h₂) hne
  · ext x
    simp only [insertElem, mem_biUnion, mem_insert, mem_erase, id_eq, mem_Icc]
    constructor
    · rintro ⟨D, rfl | ⟨_, hDP⟩, hx⟩
      · rcases mem_insert.mp hx with rfl | hxC₀
        · omega
        · have hxI : x ∈ Icc 1 (n + 1) := by
            rw [← hU]
            exact mem_biUnion.mpr ⟨_, hC₀, hxC₀⟩
          have := mem_Icc.mp hxI
          omega
      · have hxI : x ∈ Icc 1 (n + 1) := by
          rw [← hU]
          exact mem_biUnion.mpr ⟨D, hDP, hx⟩
        have := mem_Icc.mp hxI
        omega
    · intro hx
      by_cases hxn2 : x = n + 2
      · subst hxn2
        exact ⟨_, Or.inl rfl, mem_insert_self _ _⟩
      · have hxI : x ∈ Icc 1 (n + 1) := mem_Icc.mpr ⟨hx.1, by omega⟩
        rw [← hU, mem_biUnion] at hxI
        rcases hxI with ⟨D, hDP, hxD⟩
        by_cases hDC : D = blockOf (n + 1) P
        · subst hDC
          exact ⟨_, Or.inl rfl, mem_insert_of_mem hxD⟩
        · exact ⟨D, Or.inr ⟨hDC, hDP⟩, hxD⟩
  · intro D hD x hx hx2
    rcases mem_insert.mp hD with rfl | hDE
    · rcases mem_insert.mp hx with rfl | hxC
      · rcases mem_insert.mp hx2 with h1 | hx2C
        · omega
        · exfalso
          have hxI : n + 2 + 2 ∈ Icc 1 (n + 1) := by
            rw [← hU]
            exact mem_biUnion.mpr ⟨_, hC₀, hx2C⟩
          have := mem_Icc.mp hxI
          omega
      · rcases mem_insert.mp hx2 with h1 | hx2C
        · have hxn : x = n := by omega
          subst hxn
          exact mem_insert_of_mem hn1C₀
        · exact mem_insert_of_mem (hW _ hC₀ x hxC hx2C)
    · exact hW D (mem_of_mem_erase hDE) x hx hx2
  · rw [card_insertElem hC₀ hm, hCard]
  · intro D hD hn1D hn2D
    rcases mem_insert.mp hD with rfl | hDE
    · exact hn2D (mem_insert_self _ _)
    · rw [mem_erase] at hDE
      exact hDE.1 (mem_block_unique hDisj hDE.2 hC₀ hn1D hn1C₀)

lemma insert_singleton_mem_stateR {n k : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ wisemanPartitions n) (hCard : P.card = k + 1) :
    insert {n + 2} P ∈ (stateR (n + 1) (k + 1) true).filter (fun Q ↦ {n + 2} ∈ Q) := by
  have hm := forall_notMem_succ2_of_wiseman hP
  obtain ⟨hC₀, hn1C₀, _⟩ := blockOf_spec hP (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rcases mem_wisemanPartitions.mp hP with ⟨⟨hNe, hDisj, hU⟩, hW⟩
  simp only [mem_filter, stateR, mem_wisemanPartitions, IsSetPartition, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_,
    ⟨blockOf (n + 1) P, mem_insert_of_mem hC₀, hn1C₀, hm _ hC₀⟩⟩, mem_insert_self _ _⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hDP
    · exact singleton_nonempty _
    · exact hNe D hDP
  · intro D₁ hD₁ D₂ hD₂ hne
    rcases mem_insert.mp hD₁ with rfl | h₁ <;> rcases mem_insert.mp hD₂ with rfl | h₂
    · exact False.elim (hne rfl)
    · exact disjoint_singleton_left.mpr (hm D₂ h₂)
    · exact disjoint_singleton_right.mpr (hm D₁ h₁)
    · exact hDisj D₁ h₁ D₂ h₂ hne
  · rw [biUnion_insert, id_eq, hU]
    ext x
    simp only [mem_union, mem_singleton, mem_Icc]
    omega
  · intro D hD x hx hx2
    rcases mem_insert.mp hD with rfl | hDP
    · rw [mem_singleton] at hx hx2
      omega
    · exact hW D hDP x hx hx2
  · rw [card_insert_of_notMem (singleton_notMem_of_forall_notMem hm), hCard]

lemma insertElem_mem_stateR_true {n k : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ wisemanPartitions n) (hCard : P.card = k + 2)
    {C : Finset ℕ} (hC : C ∈ P) (hn1C : n + 1 ∉ C) (hnC : n ∉ C) :
    insertElem (n + 2) P C ∈ (stateR (n + 1) (k + 1) true).filter (fun Q ↦ {n + 2} ∉ Q) := by
  have hm := forall_notMem_succ2_of_wiseman hP
  obtain ⟨hC₀, hn1C₀, _⟩ := blockOf_spec hP (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hCneC₀ : C ≠ blockOf (n + 1) P := fun h ↦ hn1C (h ▸ hn1C₀)
  rcases mem_wisemanPartitions.mp hP with ⟨⟨hNe, hDisj, hU⟩, hW⟩
  simp only [mem_filter, stateR, mem_wisemanPartitions, IsSetPartition, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_,
    ⟨blockOf (n + 1) P, mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hCneC₀, hC₀⟩),
      hn1C₀, hm _ hC₀⟩⟩, singleton_notMem_insertElem hC hm hNe⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hDE
    · exact insert_nonempty _ _
    · exact hNe D (mem_of_mem_erase hDE)
  · intro D₁ hD₁ D₂ hD₂ hne
    rcases mem_insert.mp hD₁ with rfl | h₁ <;> rcases mem_insert.mp hD₂ with rfl | h₂
    · exact False.elim (hne rfl)
    · rw [mem_erase] at h₂
      exact disjoint_insert_left.mpr ⟨hm D₂ h₂.2, hDisj C hC D₂ h₂.2 (Ne.symm h₂.1)⟩
    · rw [mem_erase] at h₁
      exact disjoint_insert_right.mpr ⟨hm D₁ h₁.2, hDisj D₁ h₁.2 C hC h₁.1⟩
    · exact hDisj D₁ (mem_of_mem_erase h₁) D₂ (mem_of_mem_erase h₂) hne
  · ext x
    simp only [insertElem, mem_biUnion, mem_insert, mem_erase, id_eq, mem_Icc]
    constructor
    · rintro ⟨D, rfl | ⟨_, hDP⟩, hx⟩
      · rcases mem_insert.mp hx with rfl | hxC
        · omega
        · have hxI : x ∈ Icc 1 (n + 1) := by
            rw [← hU]
            exact mem_biUnion.mpr ⟨C, hC, hxC⟩
          have := mem_Icc.mp hxI
          omega
      · have hxI : x ∈ Icc 1 (n + 1) := by
          rw [← hU]
          exact mem_biUnion.mpr ⟨D, hDP, hx⟩
        have := mem_Icc.mp hxI
        omega
    · intro hx
      by_cases hxn2 : x = n + 2
      · subst hxn2
        exact ⟨_, Or.inl rfl, mem_insert_self _ _⟩
      · have hxI : x ∈ Icc 1 (n + 1) := mem_Icc.mpr ⟨hx.1, by omega⟩
        rw [← hU, mem_biUnion] at hxI
        rcases hxI with ⟨D, hDP, hxD⟩
        by_cases hDC : D = C
        · subst hDC
          exact ⟨_, Or.inl rfl, mem_insert_of_mem hxD⟩
        · exact ⟨D, Or.inr ⟨hDC, hDP⟩, hxD⟩
  · intro D hD x hx hx2
    rcases mem_insert.mp hD with rfl | hDE
    · rcases mem_insert.mp hx with rfl | hxC
      · rcases mem_insert.mp hx2 with h1 | hx2C
        · omega
        · exfalso
          have hxI : n + 2 + 2 ∈ Icc 1 (n + 1) := by
            rw [← hU]
            exact mem_biUnion.mpr ⟨C, hC, hx2C⟩
          have := mem_Icc.mp hxI
          omega
      · rcases mem_insert.mp hx2 with h1 | hx2C
        · have hxn : x = n := by omega
          subst hxn
          exact False.elim (hnC hxC)
        · exact mem_insert_of_mem (hW C hC x hxC hx2C)
    · exact hW D (mem_of_mem_erase hDE) x hx hx2
  · rw [card_insertElem hC hm, hCard]

lemma card_filter_allowed_stateR {n k : ℕ} {b : Bool} {P : Finset (Finset ℕ)}
    (hP : P ∈ stateR n (k + 1) b) :
    (P.filter (fun C ↦ n + 1 ∉ C ∧ n ∉ C)).card = if b then k else k + 1 := by
  simp only [stateR, mem_filter] at hP
  rcases hP with ⟨hPw, hCard, hb⟩
  obtain ⟨hC₁, hn1C₁, hUniq₁⟩ := blockOf_spec hPw (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hDisj := (mem_wisemanPartitions.mp hPw).1.2.1
  rcases b with _ | _
  · simp only [decide_eq_false_iff_not, not_exists, not_and, Classical.not_not] at hb
    have hEq : P.filter (fun C ↦ n + 1 ∉ C ∧ n ∉ C) = P.erase (blockOf (n + 1) P) := by
      ext C
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hCP, hn1, _⟩
        exact ⟨fun h ↦ hn1 (h ▸ hn1C₁), hCP⟩
      · rintro ⟨hne, hCP⟩
        have hn1 : n + 1 ∉ C := fun h ↦ hne (hUniq₁ C hCP h)
        have hn : n ∉ C := fun h ↦ hn1 (hb C hCP h)
        exact ⟨hCP, hn1, hn⟩
    rw [hEq, card_erase_of_mem hC₁, hCard]
    simp
  · simp only [decide_eq_true_eq] at hb
    rcases hb with ⟨C₀, hC₀, hnC₀, hn1C₀⟩
    have hne₀₁ : C₀ ≠ blockOf (n + 1) P := fun h ↦ hn1C₀ (h ▸ hn1C₁)
    have hEq : P.filter (fun C ↦ n + 1 ∉ C ∧ n ∉ C) =
        (P.erase (blockOf (n + 1) P)).erase C₀ := by
      ext C
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hCP, hn1, hn⟩
        exact ⟨fun h ↦ hn (h ▸ hnC₀), fun h ↦ hn1 (h ▸ hn1C₁), hCP⟩
      · rintro ⟨hne₀, hne₁, hCP⟩
        exact ⟨hCP, fun h ↦ hne₁ (hUniq₁ C hCP h),
          fun h ↦ hne₀ (mem_block_unique hDisj hCP hC₀ h hnC₀)⟩
    have hC₀mem : C₀ ∈ P.erase (blockOf (n + 1) P) := mem_erase.mpr ⟨hne₀₁, hC₀⟩
    rw [hEq, card_erase_of_mem hC₀mem, card_erase_of_mem hC₁, hCard]
    simp

theorem card_stateR_eq_dp : ∀ (n k : ℕ) (b : Bool), (stateR n k b).card = dp n k b
  | 0, k, b => card_stateR_zero k b
  | n + 1, k, false => by
      have hEq : stateR (n + 1) k false =
          (stateR n k false ∪ stateR n k true).image
            (fun P ↦ insertElem (n + 2) P (blockOf (n + 1) P)) := by
        rw [stateR_union_bool]
        ext Q
        simp only [mem_image, mem_filter]
        constructor
        · intro hQstate
          simp only [stateR, mem_filter, decide_eq_false_iff_not, not_exists, not_and,
            Classical.not_not] at hQstate
          rcases hQstate with ⟨hQw, hQcard, hSame⟩
          obtain ⟨C', hC', hn1C'⟩ := exists_block_mem_of_wiseman (x := n + 1) hQw
            (mem_Icc.mpr ⟨by omega, by omega⟩)
          have hn2C' : n + 2 ∈ C' := hSame C' hC' hn1C'
          have hQ' := (mem_wisemanPartitions.mp hQw).1
          rcases decompose_at_elem hQ'.1 hQ'.2.1 hC' hn2C' with
            ⟨rfl, _⟩ | ⟨_, hCinP, _, hQeq⟩
          · rw [mem_singleton] at hn1C'
            omega
          · have hPw := restrict_mem_wisemanPartitions hQw
            have hmP := forall_notMem_succ2_of_wiseman hPw
            have hPcard : (restrict (n + 2) Q).card = k + 1 := by
              have hc := card_insertElem hCinP hmP
              rw [← hQeq, hQcard] at hc
              exact hc.symm
            have hn1E : n + 1 ∈ C'.erase (n + 2) := mem_erase.mpr ⟨by omega, hn1C'⟩
            have hCeq := (blockOf_spec hPw (mem_Icc.mpr ⟨by omega, le_rfl⟩)).2.2
              (C'.erase (n + 2)) hCinP hn1E
            rw [hCeq] at hQeq
            exact ⟨restrict (n + 2) Q, ⟨hPw, hPcard⟩, hQeq.symm⟩
        · rintro ⟨P, ⟨hPw, hPcard⟩, rfl⟩
          exact insertElem_blockOf_mem_stateR_false hPw hPcard
      rw [hEq, card_image_of_injOn]
      · rw [card_union_of_disjoint (disjoint_stateR_bool n k),
          card_stateR_eq_dp n k false, card_stateR_eq_dp n k true]
        rfl
      · intro P₁ hP₁ P₂ hP₂ heq
        rw [stateR_union_bool] at hP₁ hP₂
        have h₁ := (mem_filter.mp hP₁).1
        have h₂ := (mem_filter.mp hP₂).1
        have hc₁ := (blockOf_spec h₁ (mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
        have hc₂ := (blockOf_spec h₂ (mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
        have hr := congrArg (restrict (n + 2)) heq
        rwa [restrict_insertElem hc₁ (forall_notMem_succ2_of_wiseman h₁)
            (mem_wisemanPartitions.mp h₁).1.1,
          restrict_insertElem hc₂ (forall_notMem_succ2_of_wiseman h₂)
            (mem_wisemanPartitions.mp h₂).1.1] at hr
  | n + 1, 0, true => by
      rw [stateR_succ_zero_true, card_empty]
      rfl
  | n + 1, k + 1, true => by
      have hSplit := (card_filter_add_card_filter_not
        (s := stateR (n + 1) (k + 1) true) (p := fun Q ↦ {n + 2} ∈ Q)).symm
      rw [hSplit]
      -- Part 1: `{n + 2} ∈ Q`
      have hPart1 : ((stateR (n + 1) (k + 1) true).filter (fun Q ↦ {n + 2} ∈ Q)) =
          (stateR n k false ∪ stateR n k true).image (fun P ↦ insert {n + 2} P) := by
        rw [stateR_union_bool]
        ext Q
        simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨hQstate, hSingQ⟩
          have hQw : Q ∈ wisemanPartitions (n + 1) := (mem_filter.mp hQstate).1
          have hQcard : Q.card = k + 2 := (mem_filter.mp hQstate).2.1
          have hQ' := (mem_wisemanPartitions.mp hQw).1
          rcases decompose_at_elem hQ'.1 hQ'.2.1 hSingQ (mem_singleton_self _) with
            ⟨_, hRestr, hQeq⟩ | ⟨hContr, _⟩
          · refine ⟨restrict (n + 2) Q, ⟨restrict_mem_wisemanPartitions hQw, ?_⟩, hQeq.symm⟩
            rw [hRestr, card_erase_of_mem hSingQ, hQcard]
            simp
          · simp at hContr
        · rintro ⟨P, ⟨hPw, hPcard⟩, rfl⟩
          exact mem_filter.mp (insert_singleton_mem_stateR hPw hPcard)
      have hCard1 : ((stateR (n + 1) (k + 1) true).filter (fun Q ↦ {n + 2} ∈ Q)).card =
          dp n k false + dp n k true := by
        rw [hPart1, card_image_of_injOn]
        · rw [card_union_of_disjoint (disjoint_stateR_bool n k),
            card_stateR_eq_dp n k false, card_stateR_eq_dp n k true]
        · intro P₁ hP₁ P₂ hP₂ heq
          rw [stateR_union_bool] at hP₁ hP₂
          have h₁ := (mem_filter.mp hP₁).1
          have h₂ := (mem_filter.mp hP₂).1
          have hr := congrArg (restrict (n + 2)) heq
          rwa [restrict_insert_singleton (forall_notMem_succ2_of_wiseman h₁)
              (mem_wisemanPartitions.mp h₁).1.1,
            restrict_insert_singleton (forall_notMem_succ2_of_wiseman h₂)
              (mem_wisemanPartitions.mp h₂).1.1] at hr
      -- Part 2: `{n + 2} ∉ Q`
      let fiberR (P : Finset (Finset ℕ)) : Finset (Finset (Finset ℕ)) :=
        (P.filter (fun C ↦ n + 1 ∉ C ∧ n ∉ C)).image (fun C ↦ insertElem (n + 2) P C)
      have hPart2 : ((stateR (n + 1) (k + 1) true).filter (fun Q ↦ {n + 2} ∉ Q)) =
          (stateR n (k + 1) false ∪ stateR n (k + 1) true).biUnion fiberR := by
        rw [stateR_union_bool]
        ext Q
        simp only [mem_biUnion, fiberR, mem_image, mem_filter]
        constructor
        · rintro ⟨hQstate, hNotSing⟩
          simp only [stateR, mem_filter, decide_eq_true_eq] at hQstate
          rcases hQstate with ⟨hQw, hQcard, C₁, hC₁, hn1C₁, hn2C₁⟩
          obtain ⟨C', hC', hn2C'⟩ := exists_block_mem_of_wiseman hQw
            (mem_Icc.mpr ⟨by omega, le_rfl⟩)
          have hQ' := (mem_wisemanPartitions.mp hQw)
          rcases decompose_at_elem hQ'.1.1 hQ'.1.2.1 hC' hn2C' with
            ⟨rfl, _⟩ | ⟨_, hCinP, _, hQeq⟩
          · exact False.elim (hNotSing hC')
          · have hPw := restrict_mem_wisemanPartitions hQw
            have hmP := forall_notMem_succ2_of_wiseman hPw
            have hPcard : (restrict (n + 2) Q).card = k + 2 := by
              have hc := card_insertElem hCinP hmP
              rw [← hQeq, hQcard] at hc
              exact hc.symm
            have hCneC₁ : C' ≠ C₁ := fun h ↦ hn2C₁ (h ▸ hn2C')
            have hn1C' : n + 1 ∉ C' := fun h ↦
              hCneC₁ (mem_block_unique hQ'.1.2.1 hC' hC₁ h hn1C₁)
            have hnC' : n ∉ C' := fun h ↦ hn1C' (hQ'.2 C' hC' n h hn2C')
            exact ⟨restrict (n + 2) Q, ⟨hPw, hPcard⟩, C'.erase (n + 2),
              ⟨hCinP, fun h ↦ hn1C' (mem_erase.mp h).2, fun h ↦ hnC' (mem_erase.mp h).2⟩,
              hQeq.symm⟩
        · rintro ⟨P, ⟨hPw, hPcard⟩, C, ⟨hCP, hn1C, hnC⟩, rfl⟩
          exact mem_filter.mp (insertElem_mem_stateR_true hPw hPcard hCP hn1C hnC)
      have hDisjFiber : ∀ P₁ ∈ stateR n (k + 1) false ∪ stateR n (k + 1) true,
          ∀ P₂ ∈ stateR n (k + 1) false ∪ stateR n (k + 1) true,
          P₁ ≠ P₂ → Disjoint (fiberR P₁) (fiberR P₂) := by
        intro P₁ hP₁ P₂ hP₂ hne
        rw [stateR_union_bool] at hP₁ hP₂
        have h₁ := (mem_filter.mp hP₁).1
        have h₂ := (mem_filter.mp hP₂).1
        rw [disjoint_left]
        intro Q hQ₁ hQ₂
        simp only [fiberR, mem_image, mem_filter] at hQ₁ hQ₂
        rcases hQ₁ with ⟨C₁, ⟨hC₁, _⟩, rfl⟩
        rcases hQ₂ with ⟨C₂, ⟨hC₂, _⟩, heq⟩
        have hr := congrArg (restrict (n + 2)) heq
        rw [restrict_insertElem hC₁ (forall_notMem_succ2_of_wiseman h₁)
            (mem_wisemanPartitions.mp h₁).1.1,
          restrict_insertElem hC₂ (forall_notMem_succ2_of_wiseman h₂)
            (mem_wisemanPartitions.mp h₂).1.1] at hr
        exact hne hr.symm
      have hCardFiber : ∀ b : Bool, ∀ P ∈ stateR n (k + 1) b,
          (fiberR P).card = if b then k else k + 1 := by
        intro b P hP
        have hPw : P ∈ wisemanPartitions n := (mem_filter.mp hP).1
        simp only [fiberR]
        rw [card_image_of_injOn]
        · exact card_filter_allowed_stateR hP
        · intro C₁ hC₁ C₂ hC₂ heq
          exact insertElem_injOn (forall_notMem_succ2_of_wiseman hPw)
            (mem_filter.mp hC₁).1 (mem_filter.mp hC₂).1 heq
      have hCard2 : ((stateR (n + 1) (k + 1) true).filter (fun Q ↦ {n + 2} ∉ Q)).card =
          (k + 1) * dp n (k + 1) false + k * dp n (k + 1) true := by
        rw [hPart2, card_biUnion hDisjFiber,
          sum_union (disjoint_stateR_bool n (k + 1)),
          sum_congr rfl (fun P hP ↦ hCardFiber false P hP),
          sum_congr rfl (fun P hP ↦ hCardFiber true P hP)]
        simp only [Bool.false_eq_true, ↓reduceIte, sum_const, smul_eq_mul,
          card_stateR_eq_dp n (k + 1) false, card_stateR_eq_dp n (k + 1) true]
        ring
      rw [hCard1, hCard2]
      simp only [dp]
      ring

/-! ## 8. Main Theorems: Refined Block-Count Identity & Gus Wiseman's Conjecture -/

/-- **Refined Block-Count Theorem for OEIS A261041**:
For all `n, k : ℕ`, the number of non-consecutive partial set partitions of `{1, ..., n}`
with `k` blocks equals the number of 1-gap-closed set partitions of `{1, ..., n + 1}`
with `k + 1` blocks. -/
theorem wiseman_conjecture_refined (n k : ℕ) :
    ((partialPartitions n).filter (fun P ↦ P.card = k)).card =
      ((wisemanPartitions n).filter (fun P ↦ P.card = k + 1)).card := by
  rw [← stateL_union_bool, ← stateR_union_bool,
    card_union_of_disjoint (disjoint_stateL_bool n k),
    card_union_of_disjoint (disjoint_stateR_bool n k),
    card_stateL_eq_dp, card_stateL_eq_dp,
    card_stateR_eq_dp, card_stateR_eq_dp]

lemma card_le_of_mem_partialPartitions {n : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ partialPartitions n) : P.card ≤ n := by
  rcases mem_partialPartitions.mp hP with ⟨hNe, hDisj, hSub, _⟩
  have h1 : P.card ≤ ∑ B ∈ P, B.card := by
    simpa using sum_le_sum (fun B hB ↦ Nat.succ_le_of_lt (card_pos.mpr (hNe B hB)))
  have h2 : ∑ B ∈ P, B.card = (P.biUnion id).card :=
    (card_biUnion (fun B₁ hB₁ B₂ hB₂ hne ↦ hDisj B₁ hB₁ B₂ hB₂ hne)).symm
  have h3 : (P.biUnion id).card ≤ (Icc 1 n).card :=
    card_le_card (biUnion_subset.mpr hSub)
  rw [Nat.card_Icc] at h3
  omega

lemma card_bounds_of_mem_wisemanPartitions {n : ℕ} {P : Finset (Finset ℕ)}
    (hP : P ∈ wisemanPartitions n) : 1 ≤ P.card ∧ P.card ≤ n + 1 := by
  rcases (mem_wisemanPartitions.mp hP).1 with ⟨hNe, hDisj, hU⟩
  obtain ⟨C, hC, _⟩ := exists_block_mem_of_wiseman (x := 1) hP (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpos : 1 ≤ P.card := Nat.succ_le_of_lt (card_pos.mpr ⟨C, hC⟩)
  have h1 : P.card ≤ ∑ B ∈ P, B.card := by
    simpa using sum_le_sum (fun B hB ↦ Nat.succ_le_of_lt (card_pos.mpr (hNe B hB)))
  have h2 : ∑ B ∈ P, B.card = (P.biUnion id).card :=
    (card_biUnion (fun B₁ hB₁ B₂ hB₂ hne ↦ hDisj B₁ hB₁ B₂ hB₂ hne)).symm
  rw [hU, Nat.card_Icc] at h2
  omega

/-- **Gus Wiseman's Conjecture on OEIS A261041 (Nov 25, 2019)**:
For every `n : ℕ`, the number `a n` of set partitions of subsets of `{1, ..., n}` with no two
consecutive integers in the same block equals the number `wisemanCount n` of set partitions of
`{1, ..., n + 1}` in which `x, x + 2 ∈ B → x + 1 ∈ B`. -/
theorem wiseman_conjecture (n : ℕ) : a n = wisemanCount n := by
  rw [a_eq_card_partialPartitions, wisemanCount]
  have hL : (partialPartitions n).card =
      ∑ k ∈ range (n + 1), ((partialPartitions n).filter (fun P ↦ P.card = k)).card := by
    apply card_eq_sum_card_fiberwise
    intro P hP
    exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le
      (card_le_of_mem_partialPartitions (mem_coe.mp hP))))
  have hR : (wisemanPartitions n).card =
      ∑ k ∈ range (n + 1), ((wisemanPartitions n).filter (fun P ↦ P.card = k + 1)).card := by
    have hR' : (wisemanPartitions n).card =
        ∑ m ∈ (range (n + 1)).image (· + 1),
          ((wisemanPartitions n).filter (fun P ↦ P.card = m)).card := by
      apply card_eq_sum_card_fiberwise
      intro P hP
      obtain ⟨h1, h2⟩ := card_bounds_of_mem_wisemanPartitions (mem_coe.mp hP)
      simp only [mem_coe, mem_image, mem_range]
      exact ⟨P.card - 1, by omega, by omega⟩
    rw [hR', sum_image (fun x _ y _ h ↦ Nat.succ.inj h)]
  rw [hL, hR]
  exact sum_congr rfl (fun k _ ↦ wiseman_conjecture_refined n k)

/-- Exact closed recurrence formula for `a n` via `dp`, allowing instant kernel verification
of higher OEIS terms `1, 2, 4, 10, 29, 97, 366, 1534, 7050, ...`. -/
theorem a_eq_sum_dp (n : ℕ) :
    a n = ∑ k ∈ range (n + 1), (dp n k false + dp n k true) := by
  rw [a_eq_card_partialPartitions]
  have hL : (partialPartitions n).card =
      ∑ k ∈ range (n + 1), ((partialPartitions n).filter (fun P ↦ P.card = k)).card := by
    apply card_eq_sum_card_fiberwise
    intro P hP
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_of_mem_partialPartitions hP))
  rw [hL]
  refine sum_congr rfl (fun k _ ↦ ?_)
  rw [← stateL_union_bool, card_union_of_disjoint (disjoint_stateL_bool n k),
    card_stateL_eq_dp, card_stateL_eq_dp]

theorem a_three : a 3 = 10 := by rw [a_eq_sum_dp]; decide
theorem a_four : a 4 = 29 := by rw [a_eq_sum_dp]; decide
theorem a_five : a 5 = 97 := by rw [a_eq_sum_dp]; decide
theorem a_six : a 6 = 366 := by rw [a_eq_sum_dp]; decide
theorem a_seven : a 7 = 1534 := by rw [a_eq_sum_dp]; decide

theorem wisemanCount_three : wisemanCount 3 = 10 := by rw [← wiseman_conjecture, a_three]
theorem wisemanCount_four : wisemanCount 4 = 29 := by rw [← wiseman_conjecture, a_four]
theorem wisemanCount_five : wisemanCount 5 = 97 := by rw [← wiseman_conjecture, a_five]

end OeisA261041

#print axioms OeisA261041.wiseman_conjecture
#print axioms OeisA261041.wiseman_conjecture_refined
