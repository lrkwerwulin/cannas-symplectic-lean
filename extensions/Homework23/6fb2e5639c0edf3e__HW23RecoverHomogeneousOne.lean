import CannasHarness.HW23InvariantDegreeOneExterior
import CannasHarness.HW23InvariantContraction

/-! Recover a genuinely smooth continuous covector field from
an arbitrary element of the existing pure degree-one submodule.
No smoothness property is added as a hypothesis on this input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2700000
noncomputable section
open ExteriorAlgebra Set Topology Filter Bundle
open scoped Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

def degreeOneEvaluation (a : Sections IM M) (v : TangentBundle IM M) : ℝ :=
  algebraMapInv (fibreInsert (evaluateTangent IM M v.2) (a v.1))

omit [IsManifold IM ∞ M] in
theorem degreeOneEvaluation_scalar (f : M → ℝ) (v : TangentBundle IM M) :
    degreeOneEvaluation M (fun p => algebraMap ℝ _ (f p)) v = 0 := by
  simp [degreeOneEvaluation,fibreInsert_scalar]

omit [IsManifold IM ∞ M] in
theorem degreeOneEvaluation_ι (w : (p : M) → Module.Dual ℝ (TangentSpace IM p))
    (v : TangentBundle IM M) :
    degreeOneEvaluation M (fun p => ι ℝ (w p)) v = w v.1 v.2 := by
  simp [degreeOneEvaluation,fibreInsert_gen,evaluateTangent,algebraMapInv]

omit [IsManifold IM ∞ M] in
theorem degreeOneEvaluation_mul (a b : Sections IM M) (v : TangentBundle IM M) :
    degreeOneEvaluation M (a*b) v = degreeOneEvaluation M a v * augment IM M b v.1 +
      augment IM M a v.1 * degreeOneEvaluation M b v := by
  simp only [degreeOneEvaluation,augment,Pi.mul_apply,fibreInsert_mul,map_add,map_mul]
  rw [show algebraMapInv (parity (a v.1)) = algebraMapInv (a v.1) from
    augment_natural (-LinearMap.id) (a v.1)]

theorem degreeOneEvaluation_germ (v : TangentBundle IM M) {a : Sections IM M}
    (ha : a ∈ germAlgebra IM M v.1) :
    ContMDiffAt (IM).tangent IR ∞ (degreeOneEvaluation M a) v := by
  have hp : ContMDiffAt (IM).tangent IM ∞ (fun u : TangentBundle IM M => u.1) v :=
    contMDiffAt_proj (TangentSpace IM)
  induction ha using Algebra.adjoin_induction with
  | mem s hs =>
    rcases hs with ⟨U,hU,h₀⟩ | ⟨f,U,hU,hf,rfl⟩ | ⟨w,U,hU,hw,rfl⟩
    · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      have ht : {u : TangentBundle IM M | u.1 ∈ U} ∈ 𝓝 v :=
        hp.continuousAt.preimage_mem_nhds hU
      exact Filter.mem_of_superset ht fun q hq => by simp [degreeOneEvaluation,h₀ q.1 hq]
    · exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (degreeOneEvaluation_scalar M f))
    · have ht : {u : TangentBundle IM M | u.1 ∈ U} ∈ 𝓝 v :=
        hp.continuousAt.preimage_mem_nhds hU
      exact (hw.contMDiffAt ht).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (degreeOneEvaluation_ι M w))
  | algebraMap r =>
    exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (degreeOneEvaluation_scalar M (fun _ => r)))
  | add a b _ _ ha hb =>
    refine (ha.add hb).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
    simp [degreeOneEvaluation,Pi.add_apply]
  | mul a b has hbs ha hb =>
    have ha' := (augment_germ IM M v.1 has).comp v hp
    have hb' := (augment_germ IM M v.1 hbs).comp v hp
    let F := degreeOneEvaluation M a
    let G := degreeOneEvaluation M b
    let f := fun u : TangentBundle IM M => augment IM M a u.1
    let g := fun u : TangentBundle IM M => augment IM M b u.1
    have hm : ContMDiff 𝓘(ℝ,ℝ × ℝ) IR ∞ (fun z : ℝ × ℝ => z.1*z.2) :=
      contDiff_mul.contMDiff
    have pf : ContMDiffAt (IM).tangent 𝓘(ℝ,ℝ × ℝ) ∞ (fun u => (F u,g u)) v :=
      (contMDiffAt_prod_module_iff _).2 ⟨ha,hb'⟩
    have pg : ContMDiffAt (IM).tangent 𝓘(ℝ,ℝ × ℝ) ∞ (fun u => (f u,G u)) v :=
      (contMDiffAt_prod_module_iff _).2 ⟨ha',hb⟩
    have h₁ : ContMDiffAt (IM).tangent IR ∞ (fun u => F u*g u) v := hm.contMDiffAt.comp v pf
    have h₂ : ContMDiffAt (IM).tangent IR ∞ (fun u => f u*G u) v := hm.contMDiffAt.comp v pg
    exact (h₁.add h₂).congr_of_eventuallyEq (Filter.Eventually.of_forall (degreeOneEvaluation_mul M a b))

variable [MulAction Circle M] [FiniteDimensional ℝ E]

abbrev actualInvariantOne := formDegree IM M (invariantForms IM M) 1

def recoveredCovector (a : actualInvariantOne (E := E) M) (p : M) : TangentSpace IM p →L[ℝ] ℝ :=
  let L₀ : Module.Dual ℝ (TangentSpace IM p) :=
    ιInv (R := ℝ) (M := Module.Dual ℝ (TangentSpace IM p)) (a.val.val p)
  let L : E →ₗ[ℝ] ℝ := L₀
  (show E →L[ℝ] ℝ from ⟨L,L.continuous_of_finiteDimensional⟩)

theorem recoveredCovector_represents (a : actualInvariantOne (E := E) M) :
    nativeCovectorExteriorSection M (recoveredCovector M a) = a.val.val := by
  funext p
  have h := a.property p
  unfold exteriorPower at h
  rw [pow_one] at h
  obtain ⟨w,hw⟩ := h
  change ι ℝ (ιInv (a.val.val p)) = a.val.val p
  rw [← hw,ExteriorAlgebra.ι_leftInverse]

theorem recoveredCovector_smooth (a : actualInvariantOne (E := E) M) :
    ContMDiff (IM).tangent IR ∞ (fun u : TangentBundle IM M => recoveredCovector M a u.1 u.2) := by
  intro v
  refine (degreeOneEvaluation_germ M v (a.val.property.1 v.1)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun u => by
    rw [← recoveredCovector_represents M a]
    exact (degreeOneEvaluation_ι M (fun p => (recoveredCovector M a p).toLinearMap) u).symm

theorem recoveredCovector_invariant (a : actualInvariantOne (E := E) M) (z : Circle) (p : M) :
    rotationPull IM M z p (nativeCovectorExteriorSection M (recoveredCovector M a) (z • p)) =
      nativeCovectorExteriorSection M (recoveredCovector M a) p := by
  rw [recoveredCovector_represents M a]
  exact a.val.property.2 z p

def exteriorDerivativeOnInvariantOne
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q)) (a : actualInvariantOne (E := E) M) :
    formDegree IM M (invariantForms IM M) 2 :=
  ⟨invariantExteriorOneDerivative M hR (recoveredCovector M a) (recoveredCovector_smooth M a)
      (recoveredCovector_invariant M a),
    invariantExteriorOneDerivative_degree M hR (recoveredCovector M a)
      (recoveredCovector_smooth M a) (recoveredCovector_invariant M a)⟩

#print axioms degreeOneEvaluation_scalar
#print axioms degreeOneEvaluation_ι
#print axioms degreeOneEvaluation_mul
#print axioms degreeOneEvaluation_germ
#print axioms recoveredCovector_represents
#print axioms recoveredCovector_smooth
#print axioms recoveredCovector_invariant

end CannasHarness.HW23
