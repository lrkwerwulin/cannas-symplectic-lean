import CannasHarness.HW23InvariantExterior
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! The actual ordinary exterior derivative on the degree-zero part
of the same smooth invariant cotangent exterior algebra as HW23 1(a).
It is the genuine manifold differential of the scalar coefficient. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open ExteriorAlgebra Topology Filter
open scoped ContDiff Manifold
namespace CannasHarness.HW23

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
local notation "IR" => 𝓘(ℝ,ℝ)

def augment (a : Sections I M) (p : M) : ℝ := algebraMapInv (a p)

omit [IsManifold I 1 M] in
theorem augment_scalar_at (a : Sections I M) (p : M)
    (ha : a p ∈ ⋀[ℝ]^0 (Module.Dual ℝ (TangentSpace I p))) :
    algebraMap ℝ _ (augment I M a p) = a p := by
  unfold exteriorPower at ha
  rw [pow_zero] at ha
  obtain ⟨r,hr⟩ := Submodule.mem_one.mp ha
  have hv : augment I M a p = r := by
    unfold augment
    rw [← hr]
    exact algebraMap_leftInverse _ r
  rw [hv,hr]

theorem augment_germ (p : M) {a : Sections I M} (ha : a ∈ germAlgebra I M p) :
    ContMDiffAt I IR ∞ (augment I M a) p := by
  induction ha using Algebra.adjoin_induction with
  | mem s hs =>
    rcases hs with ⟨U,hU,h0⟩ | ⟨f,U,hU,hf,rfl⟩ | ⟨w,U,hU,hw,rfl⟩
    · refine (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      exact Filter.mem_of_superset hU (fun q hq => by simp [augment,h0 q hq])
    · refine (hf.contMDiffAt hU).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun q => by simp [augment,algebraMapInv]
    · refine (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun q => by simp [augment,algebraMapInv]
  | algebraMap r =>
    refine (contMDiffAt_const (c := r)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun q => by
      change algebraMapInv (algebraMap ℝ _ r : ExteriorAlgebra ℝ _) = r
      exact algebraMap_leftInverse _ r
  | add a b _ _ ha hb =>
    convert ha.add hb using 1
    funext q
    exact map_add (algebraMapInv : ExteriorAlgebra ℝ _ →ₐ[ℝ] ℝ) (a q) (b q)
  | mul a b _ _ ha hb =>
    have hs : ContMDiff 𝓘(ℝ,ℝ × ℝ) IR ∞ (fun z : ℝ × ℝ => z.1 * z.2) :=
      contDiff_mul.contMDiff
    have hj : ContMDiffAt I 𝓘(ℝ,ℝ × ℝ) ∞ (fun q => (augment I M a q,augment I M b q)) p :=
      (contMDiffAt_prod_module_iff _).2 ⟨ha,hb⟩
    exact (hs.contMDiffAt.comp p hj).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => map_mul (algebraMapInv :
        ExteriorAlgebra ℝ _ →ₐ[ℝ] ℝ) (a q) (b q))

variable [MulAction Circle M]

abbrev invariantZero := formDegree I M (invariantForms I M) 0

def scalarFunction (a : invariantZero I M) : M → ℝ := augment I M a.val.val

theorem scalarFunction_smooth (a : invariantZero I M) :
    ContMDiff I IR ∞ (scalarFunction I M a) :=
  fun p => augment_germ I M p (a.val.property.1 p)

theorem scalarFunction_represents (a : invariantZero I M) (p : M) :
    algebraMap ℝ _ (scalarFunction I M a p) = a.val.val p :=
  augment_scalar_at I M a.val.val p (a.property p)

theorem scalarFunction_invariant (a : invariantZero I M) (z : Circle) (p : M) :
    scalarFunction I M a (z • p) = scalarFunction I M a p := by
  apply (ExteriorAlgebra.algebraMap_leftInverse (Module.Dual ℝ (TangentSpace I p))).injective
  rw [scalarFunction_represents]
  have e := a.val.property.2 z p
  rw [← scalarFunction_represents I M a (z • p), (rotationPull I M z p).commutes] at e
  exact e

def scalarDerivativeSection (f : M → ℝ) : Sections I M :=
  fun p => ι ℝ (mfderiv I IR f p).toLinearMap

omit [MulAction Circle M] in
theorem scalarDerivative_germ {f : M → ℝ} (h : ContMDiff I IR ∞ f) (p : M) :
    scalarDerivativeSection I M f ∈ germAlgebra I M p := by
  apply Algebra.subset_adjoin
  refine Or.inr (Or.inr ⟨fun q => (mfderiv I IR f q).toLinearMap,Set.univ,by simp,?_ ,rfl⟩)
  have hf : ContMDiff I.tangent (IR).tangent ∞ (tangentMap I IR f) :=
    h.contMDiff_tangentMap (by simp)
  have hproj : ContMDiff (IR).tangent IR ∞ (fun p : TangentBundle IR ℝ => (p.2 : ℝ)) :=
    contMDiff_snd_tangentBundle_modelSpace ℝ IR
  exact (hproj.comp hf).contMDiffOn

omit [IsManifold I 1 M] in
theorem scalarDerivative_rotation {f : M → ℝ} (hf : ContMDiff I IR ∞ f)
    (h : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p))
    (he : ∀ (z : Circle) (p : M), f (z • p) = f p) (z : Circle) (p : M) :
    rotationPull I M z p (scalarDerivativeSection I M f (z • p)) = scalarDerivativeSection I M f p := by
  have he' : f ∘ (fun q : M => z • q) = f := funext (he z)
  have eq := mfderiv_comp (x := p) (g := f) (f := fun q : M => z • q)
    ((hf (z • p)).mdifferentiableAt (by simp)) (h z p)
  rw [he'] at eq
  simp only [rotationPull,scalarDerivativeSection,ExteriorAlgebra.map_apply_ι]
  congr 1
  exact congrArg ContinuousLinearMap.toLinearMap eq.symm

def exteriorOnZero (h : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p))
    (a : invariantZero I M) : invariantForms I M :=
  ⟨scalarDerivativeSection I M (scalarFunction I M a),
    scalarDerivative_germ I M (scalarFunction_smooth I M a),
    scalarDerivative_rotation I M (scalarFunction_smooth I M a) h (scalarFunction_invariant I M a)⟩

theorem exteriorOnZero_degree
    (h : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p)) (a : invariantZero I M) :
    exteriorOnZero I M h a ∈ formDegree I M (invariantForms I M) 1 := by
  intro p
  change ι ℝ (mfderiv I IR (scalarFunction I M a) p).toLinearMap ∈ ⋀[ℝ]^1 _
  unfold exteriorPower
  rw [pow_one]
  exact ⟨_,rfl⟩

def scalarFormMul (a b : invariantZero I M) : invariantZero I M :=
  ⟨a.val*b.val,fun p => by
    simpa using fibre_wedge (a.property p) (b.property p)⟩

theorem exteriorOnZero_leibniz
    (h : ∀ z : Circle, MDifferentiable I I (fun p : M => z • p)) (a b : invariantZero I M) :
    exteriorOnZero I M h (scalarFormMul I M a b) =
      exteriorOnZero I M h a * b.val + a.val * exteriorOnZero I M h b := by
  have hf : scalarFunction I M (scalarFormMul I M a b) =
      scalarFunction I M a * scalarFunction I M b :=
    funext fun p => map_mul (algebraMapInv : ExteriorAlgebra ℝ _ →ₐ[ℝ] ℝ) (a.val.val p) (b.val.val p)
  apply Subtype.ext
  funext p
  let f := scalarFunction I M a
  let g := scalarFunction I M b
  have hd := (((scalarFunction_smooth I M a p).mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (((scalarFunction_smooth I M b p).mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
  change scalarDerivativeSection I M (scalarFunction I M (scalarFormMul I M a b)) p =
    scalarDerivativeSection I M f p * b.val.val p +
      a.val.val p * scalarDerivativeSection I M g p
  unfold scalarDerivativeSection
  let df : Module.Dual ℝ (TangentSpace I p) := (mfderiv I IR f p).toLinearMap
  let dg : Module.Dual ℝ (TangentSpace I p) := (mfderiv I IR g p).toLinearMap
  have hD : (show Module.Dual ℝ (TangentSpace I p) from (mfderiv I IR (f*g) p).toLinearMap) =
      f p • dg + g p • df := by
    ext v
    exact congrArg (fun L : E →L[ℝ] ℝ => L v) hd
  rw [hf]
  change ι ℝ (show Module.Dual ℝ (TangentSpace I p) from (mfderiv I IR (f*g) p).toLinearMap) =
    ι ℝ df * b.val.val p + a.val.val p * ι ℝ dg
  rw [hD, map_add, map_smul, map_smul, ← scalarFunction_represents I M a p,
    ← scalarFunction_represents I M b p]
  rw [← Algebra.commutes (g p),
    ← Algebra.smul_def, ← Algebra.smul_def, add_comm]

#print axioms augment_scalar_at
#print axioms augment_germ
#print axioms scalarFunction_smooth
#print axioms scalarFunction_represents
#print axioms scalarFunction_invariant
#print axioms scalarDerivative_germ
#print axioms scalarDerivative_rotation
#print axioms exteriorOnZero_degree
#print axioms exteriorOnZero_leibniz

end CannasHarness.HW23
