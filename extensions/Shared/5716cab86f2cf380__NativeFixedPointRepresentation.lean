import CannasHarness.NativeJointTangentContinuity

open Bundle
open scoped Manifold
noncomputable section

namespace CannasHarness.NativeDelzant

variable {E H F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [PreconnectedSpace M]
    [IsManifold (𝓘(ℝ, E)) 1 M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M]
    [FaithfulSMul (Multiplicative (UnitTorus n)) M]
    [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H} [IsManifold J 1 (UnitTorus n)]

local notation "MI" => 𝓘(ℝ, E)

omit [CompleteSpace E] [T2Space M] [PreconnectedSpace M] [IsManifold (𝓘(ℝ, E)) 1 M] [FaithfulSMul (Multiplicative (UnitTorus n)) M] [IsManifold J 1 (UnitTorus n)] in
private theorem torus_slice_contMDiff
    (hs : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (t : Multiplicative (UnitTorus n)) :
    ContMDiff MI MI 1 (fun y : M => t • y) := by
  exact hs.comp ((contMDiff_const (c := t.toAdd)).prodMk contMDiff_id)

private def torusTangentOperator (x : M) (t : Multiplicative (UnitTorus n)) : E →L[ℝ] E :=
  mfderiv MI MI (fun y : M => t • y) x

/-- The true derivative at a common fixed point, with the underlying
tangent-space model identified with its actual Mathlib model vector space. -/
def torusFixedPointRepresentation (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2)) :
    Multiplicative (UnitTorus n) →* (E →L[ℝ] E) where
  toFun := torusTangentOperator x
  map_one' := by
    have he : (fun y : M => (1 : Multiplicative (UnitTorus n)) • y) = id :=
      funext (one_smul _)
    unfold torusTangentOperator
    rw [he, mfderiv_id]
    rfl
  map_mul' s t := by
    have hm : (fun y : M => (s * t) • y) =
        (fun y : M => s • y) ∘ (fun y : M => t • y) :=
      funext (mul_smul s t)
    unfold torusTangentOperator
    rw [hm, mfderiv_comp x
      (((torus_slice_contMDiff h s).mdifferentiable one_ne_zero) (t • x))
      (((torus_slice_contMDiff h t).mdifferentiable one_ne_zero) x), hx t]
    rfl

omit [CompleteSpace E] [T2Space M] [PreconnectedSpace M] [IsManifold (𝓘(ℝ, E)) 1 M] [FaithfulSMul (Multiplicative (UnitTorus n)) M] [IsManifold J 1 (UnitTorus n)] in
theorem torusFixedPointRepresentation_apply (x : M)
    (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (hs : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2))
    (t : Multiplicative (UnitTorus n)) :
    torusFixedPointRepresentation x hx hs t = torusTangentOperator x t := rfl

/-- The actual fixed-point representation is faithful, not just its
restriction to finite-order or generic elements. -/
theorem torusFixedPointRepresentation_injective (x : M)
    (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2)) :
    Function.Injective (torusFixedPointRepresentation x hx h) := by
  intro s t he
  change s.toAdd = t.toAdd
  apply jointly_smooth_torus_tangent_fiber_action_injective (x := x) (J := J) h
  funext v
  change (⟨s • x, mfderiv MI MI (fun y : M => s • y) x v⟩ : TangentBundle MI M) =
      ⟨t • x, mfderiv MI MI (fun y : M => t • y) x v⟩
  have hv := DFunLike.congr_fun he v
  change mfderiv MI MI (fun y : M => s • y) x v =
    mfderiv MI MI (fun y : M => t • y) x v at hv
  exact congrArg₂ (fun (p : M) (u : E) => (⟨p,u⟩ : TangentBundle MI M))
    ((hx s).trans (hx t).symm) hv

end CannasHarness.NativeDelzant
