import CannasHarness.NativeTorusActualTangentFaithful

open Bundle Function
open scoped Manifold ContDiff
noncomputable section

namespace CannasHarness.NativeDelzant

section JointMap

variable {U V F E N M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace N] [ChartedSpace U N] [TopologicalSpace M] [ChartedSpace V M]
    {J : ModelWithCorners ℝ F U} {I : ModelWithCorners ℝ E V}
    [IsManifold J 1 N] [IsManifold I 1 M]

/-- A jointly C¹ family has continuous true derivative evaluation in
its parameter. The inserted vector in the parameter direction is zero. -/
theorem continuous_tangent_evaluation_of_joint_contMDiff {f : N × M → M}
    (h : ContMDiff (J.prod I) I 1 f) (x : M) (v : TangentSpace I x) :
    Continuous (fun t : N => tangentMap I I (fun y : M => f (t,y))
      (⟨x,v⟩ : TangentBundle I M)) := by
  let z : N → TangentBundle J N := zeroSection F (TangentSpace J)
  let w : TangentBundle I M := ⟨x,v⟩
  let combine := (equivTangentBundleProd J N I M).symm
  have hc : Continuous combine :=
    (contMDiff_equivTangentBundleProd_symm (I := J) (I' := I) (n := 0)).continuous
  have hz' : ContMDiff J (J.prod 𝓘(ℝ, F)) 0 z := Bundle.contMDiff_zeroSection ℝ (TangentSpace J)
  have hz : Continuous z := hz'.continuous
  have ht := h.continuous_tangentMap le_rfl
  have htot : Continuous (fun t : N => tangentMap (J.prod I) I f (combine (z t,w))) :=
    ht.comp (hc.comp (hz.prodMk continuous_const))
  convert htot using 1
  funext t
  let sl : M → N × M := fun y => (t,y)
  have hs : ContMDiff I (J.prod I) 1 sl :=
    (contMDiff_const (c := t)).prodMk contMDiff_id
  have hh := tangentMap_comp (h.mdifferentiable one_ne_zero) (hs.mdifferentiable one_ne_zero)
  have hsl : tangentMap I (J.prod I) sl w = combine (z t,w) := by
    change (⟨(t,x), mfderiv I (J.prod I) sl x v⟩ :
      TangentBundle (J.prod I) (N × M)) = ⟨(t,x),(0,v)⟩
    rw [show sl = (fun y : M => ((fun _ : M => t) y, id y)) from rfl,
      mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
    rfl
  change tangentMap I I (f ∘ sl) w = _
  rw [hh, Function.comp_apply, hsl]

end JointMap

section Torus

variable {E H F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [PreconnectedSpace M]
    [IsManifold (𝓘(ℝ, E)) 1 M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M]
    [FaithfulSMul (Multiplicative (UnitTorus n)) M]
    [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H} [IsManifold J 1 (UnitTorus n)]

/-- For a genuinely jointly C¹ effective torus action, its tangent
action along a fiber is injective in the torus element, with no
separate continuity assumption on the derivative. In particular this
gives the faithful tangent representation at a torus fixed point. -/
theorem jointly_smooth_torus_tangent_fiber_action_injective {x : M}
    (h : ContMDiff (J.prod 𝓘(ℝ, E)) (𝓘(ℝ, E)) 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2)) :
    Function.Injective (fun t : UnitTorus n => fun v : TangentSpace (𝓘(ℝ, E)) x =>
      tangentMap (𝓘(ℝ, E)) (𝓘(ℝ, E)) (fun y : M => Multiplicative.ofAdd t • y)
        (⟨x,v⟩ : TangentBundle (𝓘(ℝ, E)) M)) := by
  refine torus_tangent_fiber_action_injective (fun t => ?_) (fun v => ?_)
  · exact h.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  · exact continuous_tangent_evaluation_of_joint_contMDiff h x v

end Torus

end CannasHarness.NativeDelzant
