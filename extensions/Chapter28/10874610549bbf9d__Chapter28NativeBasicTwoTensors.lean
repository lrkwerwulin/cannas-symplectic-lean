import CannasHarness.Chapter28ActualRelativeLiftBasic

/-! Actual full-H/kernel-basic two-tensors. Pointwise fiber descent is
PROVED from the actual H relation and native projection derivative, not
assumed as a quotient-valued tensor or a normal-form equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualNormalStabilizerAction
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualRelativeLiftBasic

section LinearTwo
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem tensorTwo_skew (B : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) : B ![u,v] = -B ![v,u] := by
  have h := B.toAlternatingMap.map_swap ![u,v] (by decide : (0 : Fin 2) ≠ 1)
  have he : (![u,v] : Fin 2 → V) ∘ Equiv.swap 0 1 = ![v,u] := by funext i; fin_cases i <;> rfl
  rw [he] at h
  exact (neg_eq_iff_eq_neg.mpr h).symm

theorem tensorTwo_sub_first (B : V [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V) :
    B ![u-v,w] = B ![u,w] - B ![v,w] := by
  have h := congrArg (fun A : V [⋀^Fin 1]→L[ℝ] ℝ ↦ A ![w]) (map_sub B.curryLeft u v)
  exact h

/-- Equality of actual projected vectors suffices to evaluate a kernel-
horizontal alternating two-tensor, in both slots. -/
theorem tensorTwo_same_projection (A : V →L[ℝ] W) (B : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hB : ∀ u v, A u = 0 → B ![u,v] = 0)
    (u v u' v' : V) (hu : A u = A u') (hv : A v = A v') : B ![u,v] = B ![u',v'] := by
  have hFirst (x y z : V) (he : A x = A y) : B ![x,z] = B ![y,z] := by
    have h0 := hB (x-y) z (by rw [map_sub,he,sub_self])
    rw [tensorTwo_sub_first] at h0
    exact sub_eq_zero.mp h0
  calc
    B ![u,v] = B ![u',v] := hFirst u u' v hu
    _ = -B ![v,u'] := tensorTwo_skew B u' v
    _ = -B ![v',u'] := congrArg Neg.neg (hFirst v v' u' hv)
    _ = B ![u',v'] := (tensorTwo_skew B u' v').symm
end LinearTwo

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C)

/-- The SAME native product atlas, re-exposed through the definitional
ModelProd tag as required by the archived self-model Form interface.
No new charts/topology or quotient structure are chosen. -/
@[implicit_reducible]
def associatedSourceChartedSpace : ChartedSpace (D × N) (G × normalOpen T) :=
  inferInstanceAs (ChartedSpace (ModelProd D N) (G × normalOpen T))

/-- Literal native derivative of the original quotient projection. -/
def projectionDifferential (z : G × normalOpen T) : (D × N) →L[ℝ] E := by
  letI := tubeChartedSpace T
  exact mfderiv ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) 𝓘(ℝ,E) (tubeProjection T) z

/-- Explicit source data, NOT a descended tensor or claimed model form.
H is the actual FULL subgroup, and vertical means the actual ker(dpi). -/
structure NativeBasicTwo (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) : Prop where
  horizontal : ∀ z u v, projectionDifferential T z u = 0 → omega z ![u,v] = 0
  invariant : ∀ (h : ↥(ψ.stabilizer p)) (z : G × normalOpen T) (u v : D × N),
    omega (nativeAssociatedMap T h z) ![nativeAssociatedDifferential T h z u,nativeAssociatedDifferential T h z v] = omega z ![u,v]

/-- Equality in the unchanged actual quotient gives a literal full-H
source map between representatives, not just a homeomorphism to M. -/
theorem equal_projection_full_H (z w : G × normalOpen T)
    (h : tubeProjection T z = tubeProjection T w) :
    ∃ a : ↥(ψ.stabilizer p), w = nativeAssociatedMap T a z := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  obtain ⟨a,hg,hv⟩ := (T.relation_exact z.1 w.1 z.2 w.2).mp (Quotient.exact h)
  refine ⟨a,?_⟩
  apply Prod.ext
  · change w.1 = z.1*a.val⁻¹
    rw [hg,mul_assoc,mul_inv_cancel,mul_one]
  · apply Subtype.ext
    exact hv

/-- True representative-independent value from full-H invariance and
actual native kernel horizontality, no fiber-descent premise supplied. -/
theorem native_basic_fiber_values [LieGroup 𝓘(ℝ,D) ∞ G]
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ)
    (hBasic : NativeBasicTwo T omega) (z w : G × normalOpen T)
    (hq : tubeProjection T z = tubeProjection T w) (u v u' v' : D × N)
    (hu : projectionDifferential T z u = projectionDifferential T w u')
    (hv : projectionDifferential T z v = projectionDifferential T w v') :
    omega z ![u,v] = omega w ![u',v'] := by
  obtain ⟨a,rfl⟩ := equal_projection_full_H T z w hq
  have hdu : projectionDifferential T (nativeAssociatedMap T a z) (nativeAssociatedDifferential T a z u) =
      projectionDifferential T (nativeAssociatedMap T a z) u' :=
    (nativeAssociatedDifferential_projection T a z u).trans hu
  have hdv : projectionDifferential T (nativeAssociatedMap T a z) (nativeAssociatedDifferential T a z v) =
      projectionDifferential T (nativeAssociatedMap T a z) v' :=
    (nativeAssociatedDifferential_projection T a z v).trans hv
  exact (hBasic.invariant a z u v).symm.trans
    (tensorTwo_same_projection _ _ (hBasic.horizontal _) _ _ _ _ hdu hdv)
end CannasHarness.Chapter28NativeBasicTwoTensors
