import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Cazenave, Conjecture 2 (#20829)

The second-largest adjacency eigenvalue of a connected simple graph need not be
at most its largest ordinary Laplacian eigenvalue minus two.
Source: https://arxiv.org/html/2611.03879v1#S7

The use of Mathlib's ordered eigenvalues and the spectrum-to-eigenvalues bridge
was informed by LuminaBench's spectral-rank-bounds formalization (MIT):
https://github.com/LuminaBench/solved-conjectures/tree/main/solves/spectral-rank-bounds
The graph and exact certificates here are independent of that result.
-/
namespace Cazenave20829

open Matrix SimpleGraph
open Set
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 2048

/-- Second-largest eigenvalue, with multiplicity. -/
noncomputable def secondAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) : ℝ :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, by simp; omega⟩

/-- Largest eigenvalue of the ordinary degree-minus-adjacency Laplacian. -/
noncomputable def largestLap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) : ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by simp; omega⟩

abbrev V := Fin 11

private def edges : List (V × V) :=
  [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3),
   (4, 6), (4, 7), (5, 6), (5, 7), (6, 7),
   (0, 8), (8, 9), (9, 10), (10, 4)]

private def adjacent (i j : V) : Prop := (i,j) ∈ edges ∨ (j,i) ∈ edges

private instance (i j : V) : Decidable (adjacent i j) := by unfold adjacent; infer_instance

/-- Two diamonds joined at the roots by a four-edge path. -/
def witness : SimpleGraph V where
  Adj := adjacent
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by fin_cases v <;> contradiction⟩

instance : DecidableRel witness.Adj := fun i j =>
  inferInstanceAs (Decidable (adjacent i j))

theorem witness_connected : witness.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable witness).mpr
  let step (i j : V) (h : witness.Adj i j) := h.reachable
  refine ⟨(9 : V), ?_⟩
  intro v
  have l8 := step 9 8 (by decide)
  have l0 := l8.trans (step 8 0 (by decide))
  have l2 := l0.trans (step 0 2 (by decide))
  have r10 := step 9 10 (by decide)
  have r4 := r10.trans (step 10 4 (by decide))
  have r6 := r4.trans (step 4 6 (by decide))
  fin_cases v
  · exact l0
  · exact l2.trans (step 2 1 (by decide))
  · exact l2
  · exact l0.trans (step 0 3 (by decide))
  · exact r4
  · exact r6.trans (step 6 5 (by decide))
  · exact r6
  · exact r4.trans (step 4 7 (by decide))
  · exact l8
  · exact SimpleGraph.Reachable.refl _
  · exact r10

private theorem vecLit0 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 0 = a0 := rfl

private theorem vecLit1 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 1 = a1 := rfl

private theorem vecLit2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 2 = a2 := rfl

private theorem vecLit3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 3 = a3 := rfl

private theorem vecLit4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 4 = a4 := rfl

private theorem vecLit5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 5 = a5 := rfl

private theorem vecLit6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 6 = a6 := rfl

private theorem vecLit7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 7 = a7 := rfl

private theorem vecLit8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 8 = a8 := rfl

private theorem vecLit9 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 9 = a9 := rfl

private theorem vecLit10 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    (![ a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : V → α) 10 = a10 := rfl

private theorem sumV (f : V → ℝ) :
    (∑ i : V, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

private def actionVec (x : V → ℝ) : V → ℝ :=
  ![x 2 + x 3 + x 8, x 2 + x 3, x 0 + x 1 + x 3, x 0 + x 1 + x 2,
    x 6 + x 7 + x 10, x 6 + x 7, x 4 + x 5 + x 7, x 4 + x 5 + x 6,
    x 0 + x 9, x 8 + x 10, x 4 + x 9]
private theorem adj_action (x : V → ℝ) :
    (witness.adjMatrix ℝ) *ᵥ x = actionVec x := by
  have parse (i j : V) : (if witness.Adj i j then (1:ℝ) else 0) = (if decide (witness.Adj i j) then 1 else 0) := by simp
  funext i
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix, Matrix.of_apply, sumV, parse]
  fin_cases i <;>
     simp (disch := decide) only [if_pos, if_neg, zero_mul, one_mul, zero_add, add_zero,
       actionVec, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> ring

private def minusPoly (t : ℝ) : ℝ := (t^2 - t - 2) * (t^2 - 1) - 2 * t^2
private def plusPoly (t : ℝ) : ℝ := (t^2 - t - 2) * (t^2 - 3) - 2 * (t^2 - 2)

private def minusVec (t : ℝ) : V → ℝ :=
  ![2*t^2, 2*(t^2-1), t*(t^2-1), t*(t^2-1),
    -(2*t^2), -(2*(t^2-1)), -(t*(t^2-1)), -(t*(t^2-1)), 2*t, 0, -(2*t)]

private def plusVec (t : ℝ) : V → ℝ :=
  ![2*(t^2-2), 2*(t^2-3), t*(t^2-3), t*(t^2-3),
    2*(t^2-2), 2*(t^2-3), t*(t^2-3), t*(t^2-3), 2*t, 4, 2*t]

private theorem minus_root : ∃ t, (293/111 : ℝ) < t ∧ t < 8/3 ∧ minusPoly t = 0 := by
  have hc : Continuous minusPoly := by unfold minusPoly; fun_prop
  have ht : (0 : ℝ) ∈ Icc (minusPoly (293/111)) (minusPoly (8/3)) := by
    constructor <;> norm_num [minusPoly]
  obtain ⟨t, h, he⟩ := intermediate_value_Icc (by norm_num : (293/111 : ℝ) ≤ 8/3) hc.continuousOn ht
  refine ⟨t, lt_of_le_of_ne h.1 ?_, lt_of_le_of_ne h.2 ?_, he⟩
  · intro e; rw [← e] at he; norm_num [minusPoly] at he
  · intro e; rw [e] at he; norm_num [minusPoly] at he

private theorem plus_root : ∃ t, (8/3 : ℝ) < t ∧ t < 27/10 ∧ plusPoly t = 0 := by
  have hc : Continuous plusPoly := by unfold plusPoly; fun_prop
  have ht : (0 : ℝ) ∈ Icc (plusPoly (8/3)) (plusPoly (27/10)) := by
    constructor <;> norm_num [plusPoly]
  obtain ⟨t, h, he⟩ := intermediate_value_Icc (by norm_num : (8/3 : ℝ) ≤ 27/10) hc.continuousOn ht
  refine ⟨t, lt_of_le_of_ne h.1 ?_, lt_of_le_of_ne h.2 ?_, he⟩
  · intro e; rw [← e] at he; norm_num [plusPoly] at he
  · intro e; rw [e] at he; norm_num [plusPoly] at he

private theorem minus_eigen (t : ℝ) (ht : minusPoly t = 0) :
    (witness.adjMatrix ℝ) *ᵥ minusVec t = t • minusVec t := by
  unfold minusPoly at ht
  rw [adj_action]
  funext i
  fin_cases i <;>
    simp only [actionVec, minusVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero',
      Matrix.cons_val_succ', vecLit0, vecLit1, vecLit2, vecLit3, vecLit4, vecLit5, vecLit6, vecLit7, vecLit8, vecLit9, vecLit10] <;>
    first | linear_combination ht | linear_combination -ht | ring

private theorem plus_eigen (t : ℝ) (ht : plusPoly t = 0) :
    (witness.adjMatrix ℝ) *ᵥ plusVec t = t • plusVec t := by
  unfold plusPoly at ht
  rw [adj_action]
  funext i
  fin_cases i <;>
    simp only [actionVec, plusVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero',
      Matrix.cons_val_succ', vecLit0, vecLit1, vecLit2, vecLit3, vecLit4, vecLit5, vecLit6, vecLit7, vecLit8, vecLit9, vecLit10] <;>
    first | linear_combination ht | linear_combination -ht | ring

private theorem realize_eigenvalue {A : Matrix V V ℝ} (H : A.IsHermitian)
    {u : V → ℝ} (hu : u ≠ 0) {t : ℝ} (he : A *ᵥ u = t • u) :
    ∃ i, H.eigenvalues₀ i = t := by
  have hs : t ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨u, hu, ?_⟩
    simp [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, he]
  rw [H.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i, hi⟩ := hs
  exact ⟨_, hi⟩

theorem adjacency_lower : (293/111 : ℝ) < secondAdj witness (by decide) := by
  obtain ⟨t, ht, ht', hz⟩ := minus_root
  obtain ⟨s, hs, hs', hw⟩ := plus_root
  have hn : minusVec t ≠ 0 := by
    intro e
    have ee := congrFun e (8 : V)
    change 2*t = 0 at ee
    linarith
  have hm : plusVec s ≠ 0 := by
    intro e
    have ee := congrFun e (9 : V)
    change (4 : ℝ) = 0 at ee
    norm_num at ee
  let H := witness.isHermitian_adjMatrix ℝ
  obtain ⟨i, hi⟩ := realize_eigenvalue H hn (minus_eigen t hz)
  obtain ⟨j, hj⟩ := realize_eigenvalue H hm (plus_eigen s hw)
  have hij : j < i := by
    by_contra e
    have h := H.eigenvalues₀_antitone (le_of_not_gt e)
    rw [hi, hj] at h
    linarith
  change (293/111 : ℝ) < H.eigenvalues₀ ⟨1, by decide⟩
  have hh : (⟨1, by decide⟩ : Fin (Fintype.card V)) ≤ i := by
    have h : j.val < i.val := hij
    change 1 ≤ i.val
    omega
  rw [← hi] at ht
  exact ht.trans_le (H.eigenvalues₀_antitone hh)

private noncomputable def lapCertificate (x : V → ℝ) : ℝ :=
  (13/1) * (x 0 + (8/13) * x 2 + (8/13) * x 3 + (8/13) * x 8)^2 +
  (21/1) * (x 1 + (8/21) * x 2 + (8/21) * x 3)^2 +
  (1373/273) * (x 2 + (8/1373) * x 3 - (1344/1373) * x 8)^2 +
  (6905/1373) * (x 3 - (1344/1381) * x 8)^2 +
  (13/1) * (x 4 + (8/13) * x 6 + (8/13) * x 7 + (8/13) * x 10)^2 +
  (21/1) * (x 5 + (8/21) * x 6 + (8/21) * x 7)^2 +
  (1373/273) * (x 6 + (8/1373) * x 7 - (1344/1373) * x 10)^2 +
  (6905/1373) * (x 7 - (1344/1381) * x 10)^2 +
  (8969/1381) * (x 8 + (11048/8969) * x 9)^2 +
  (99965/8969) * (x 9 + (71752/99965) * x 10)^2 +
  (103869989/138051665) * (x 10)^2

private def degs : V → ℕ := ![3, 2, 3, 3, 3, 2, 3, 3, 2, 2, 2]

private theorem degs_eq (i : V) : witness.degree i = degs i := by
  fin_cases i <;> decide

/-- A rational LDL certificate written as a sum of weighted squares. -/
private theorem lap_certificate_identity (x : V → ℝ) :
    37 * (x ⬝ᵥ x) - 8 * (x ⬝ᵥ ((witness.lapMatrix ℝ) *ᵥ x)) = lapCertificate x := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, adj_action]
  simp only [dotProduct, Pi.sub_apply, SimpleGraph.degMatrix_mulVec_apply, degs_eq, sumV]
  norm_num [degs, actionVec, lapCertificate, Matrix.cons_val_zero', Matrix.cons_val_succ',
    vecLit0, vecLit1, vecLit2, vecLit3, vecLit4, vecLit5, vecLit6, vecLit7, vecLit8, vecLit9, vecLit10]
  ring

private theorem lap_certificate_nonneg (x : V → ℝ) : 0 ≤ lapCertificate x := by
  unfold lapCertificate
  positivity

theorem laplacian_upper : largestLap witness (by decide) ≤ (37/8 : ℝ) := by
  let H := witness.isHermitian_lapMatrix ℝ
  let j : V := (Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨0, by decide⟩
  let u := H.eigenvectorBasis j
  have h1 : (⇑u) ⬝ᵥ (⇑u) = 1 := by
    have he : Inner.inner ℝ u u = 1 := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖H.eigenvectorBasis j‖ ^ 2 = (1 : ℝ)
      rw [H.eigenvectorBasis.orthonormal.1 j]
      norm_num
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using he
  have h2 : (⇑u) ⬝ᵥ ((witness.lapMatrix ℝ) *ᵥ (⇑u)) = H.eigenvalues j := by
    have he := H.eigenvalues_eq j
    simpa only [RCLike.re_to_real, star_trivial] using he.symm
  have hh := lap_certificate_nonneg (⇑u)
  rw [← lap_certificate_identity, h1, h2] at hh
  have hb : H.eigenvalues j ≤ (37/8 : ℝ) := by linarith
  simpa only [Matrix.IsHermitian.eigenvalues, j, Equiv.symm_apply_apply, largestLap] using hb

/-- A connected simple graph with a strict reversal of Cazenave's bound. -/
theorem witness_violates : witness.Connected ∧
    largestLap witness (by decide) - 2 < secondAdj witness (by decide) := by
  refine ⟨witness_connected, ?_⟩
  have ha := adjacency_lower
  have hl := laplacian_upper
  linarith

/-- The strict violation exceeds the margin certified by the exact Python checker. -/
theorem quantitative_margin :
    (13/888 : ℝ) < secondAdj witness (by decide) - (largestLap witness (by decide) - 2) := by
  have ha := adjacency_lower
  have hl := laplacian_upper
  linarith

/-- Literal negation of the universal claim, with the two ordered matrix eigenvalues. -/
theorem disproof : ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n), G.Connected → secondAdj G hn ≤ largestLap G hn - 2 := by
  intro h
  exact (not_le_of_gt witness_violates.2) (h 11 witness (by decide) witness_violates.1)

end Cazenave20829

#print axioms Cazenave20829.quantitative_margin
#print axioms Cazenave20829.disproof
