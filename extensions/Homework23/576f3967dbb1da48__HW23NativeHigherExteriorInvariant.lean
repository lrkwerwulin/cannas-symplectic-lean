import CannasHarness.HW23ChartGermAllDegreeSmooth

/-! The true exterior derivative on every homogeneous degree of the
original circle-invariant exterior algebra. Local closure is proved
using finite cotangent wedge coordinates and a genuine native chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000
noncomputable section
open ExteriorAlgebra Set Topology Filter
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem chartNativeAlternating_smoothOn (n : ℕ) (x : M) (s : Sections IM M)
    (hs : ∀ p, s ∈ germAlgebra IM M p) :
    ContDiffOn ℝ ∞ (chartNativeAlternating M n x s) (extChartAt IM x).target := by
  intro q hq
  let p := (extChartAt IM x).symm q
  have hP : p ∈ (extChartAt IM x).source := (extChartAt IM x).map_target hq
  have h := (chartNativeAlternating_smoothAt_of_germ M n x p hP s (hs p)).contDiffWithinAt
    (s := (extChartAt IM x).target)
  have he : extChartAt IM x p = q := (extChartAt IM x).right_inv hq
  simpa only [he] using h

theorem chartNativeExtDeriv_smoothOn (n : ℕ) (x : M) (s : Sections IM M)
    (hs : ∀ p, s ∈ germAlgebra IM M p) :
    ContDiffOn ℝ ∞ (extDeriv (chartNativeAlternating M n x s)) (extChartAt IM x).target := by
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ (n := n)
  have h := (chartNativeAlternating_smoothOn M n x s hs).fderiv_of_isOpen
    (standardExtChartTarget_open M x) (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ from by simp)
  change ContDiffOn ℝ ∞ (fun q => ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (chartNativeAlternating M n x s) q)) (extChartAt IM x).target
  simpa only [L,Function.comp_def,ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply] using
    L.contDiff.comp_contDiffOn h

theorem chartNativeExtDeriv_coeff_smoothOn (n : ℕ) (x : M) (s : Sections IM M)
    (hs : ∀ p, s ∈ germAlgebra IM M p) (t : exteriorIndices E (n+1)) :
    ContDiffOn ℝ ∞ (fun q => extDeriv (chartNativeAlternating M n x s) q (nativeBasisTuple (n+1) t))
      (extChartAt IM x).target := by
  let L := ContinuousAlternatingMap.apply ℝ E ℝ (nativeBasisTuple (n+1) t)
  exact L.contDiff.comp_contDiffOn (chartNativeExtDeriv_smoothOn M n x s hs)

def localModelCoframeSection (x : M) (i : Fin (Module.finrank ℝ E)) : Sections IM M :=
  scalarDerivativeSection IM M (scalarPulledByChart M x (modelCoframe i))

theorem localModelCoframeSection_germ (x p : M) (hp : p ∈ (extChartAt IM x).source)
    (i : Fin (Module.finrank ℝ E)) : localModelCoframeSection M x i ∈ germAlgebra IM M p :=
  scalarDerivativeSection_local M (isOpen_extChartAt_source x)
    (chartScalar_smoothOn M x (modelCoframe i).contDiff.contDiffOn) hp

theorem localModelCoframeSection_at (x p : M) (hp : p ∈ (extChartAt IM x).source)
    (i : Fin (Module.finrank ℝ E)) :
    localModelCoframeSection M x i p =
      ExteriorAlgebra.map (chartOutLinear M x p).dualMap
        (ι ℝ (modelCoframe i : E →L[ℝ] ℝ).toLinearMap) := by
  unfold localModelCoframeSection
  rw [chartScalar_derivative M x p hp (modelCoframe i).differentiableAt,
    (modelCoframe i).fderiv,ExteriorAlgebra.map_apply_ι]

def localNativeWedgeSection (n : ℕ) (x : M) (t : exteriorIndices E n) : Sections IM M :=
  (List.ofFn (fun i => localModelCoframeSection M x (Set.powersetCard.ofFinEmbEquiv.symm t i))).prod

theorem localNativeWedgeSection_germ (n : ℕ) (x p : M)
    (hp : p ∈ (extChartAt IM x).source) (t : exteriorIndices E n) :
    localNativeWedgeSection M n x t ∈ germAlgebra IM M p := by
  unfold localNativeWedgeSection
  apply (germAlgebra IM M p).list_prod_mem
  intro v hv
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hv
  exact localModelCoframeSection_germ M x p hp _

theorem localNativeWedgeSection_at (n : ℕ) (x p : M)
    (hp : p ∈ (extChartAt IM x).source) (t : exteriorIndices E n) :
    localNativeWedgeSection M n x t p =
      ExteriorAlgebra.map (chartOutLinear M x p).dualMap (nativeBasisWedge n t) := by
  unfold localNativeWedgeSection nativeBasisWedge
  unfold ιMulti_family
  rw [ιMulti_apply]
  change (Pi.evalMonoidHom (fun p : M => EA (Module.Dual ℝ (TangentSpace IM p))) p)
      (List.ofFn _).prod = _
  rw [map_list_prod, map_list_prod,List.map_ofFn,List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact localModelCoframeSection_at M x p hp _

theorem nativeExteriorDerivative_germ (n : ℕ) (s : Sections IM M)
    (hs : ∀ q, s ∈ germAlgebra IM M q) (p : M) :
    nativeExteriorDerivative M n s ∈ germAlgebra IM M p := by
  let a := extChartAt IM p
  let g := fun t : exteriorIndices E (n+1) => fun q : E =>
    extDeriv (chartNativeAlternating M n p s) q (nativeBasisTuple (n+1) t)
  let e : exteriorIndices E (n+1) → Sections IM M := fun t => localNativeWedgeSection M (n+1) p t
  let b := fun t => fun q : M => algebraMap ℝ (EA (Module.Dual ℝ (TangentSpace IM q)))
    (scalarPulledByChart M p (g t) q)
  let z : Sections IM M := ∑ t : exteriorIndices E (n+1), b t * e t
  have hp : p ∈ a.source := mem_extChartAt_source p
  have hU : IsOpen a.source := isOpen_extChartAt_source p
  have hB (t : exteriorIndices E (n+1)) : b t ∈ germAlgebra IM M p :=
    Algebra.subset_adjoin (Or.inr (Or.inl ⟨_,a.source,hU.mem_nhds hp,
      chartScalar_smoothOn M p (chartNativeExtDeriv_coeff_smoothOn M n p s hs t),rfl⟩))
  have hZ : z ∈ germAlgebra IM M p :=
    (germAlgebra IM M p).sum_mem (fun t _ => (germAlgebra IM M p).mul_mem (hB t)
      (localNativeWedgeSection_germ M (n+1) p p hp t))
  apply germAlgebra_eventuallyEq M p hZ
  filter_upwards [hU.mem_nhds hp] with q hq
  have hQ := (chartNativeAlternating_smoothAt_of_germ M n p q hq s (hs q)).differentiableAt
    (by simp)
  unfold nativeExteriorDerivative
  rw [nativeExteriorDerivativeAtChart_independent M n s q p q (mem_extChartAt_source q) hq hQ]
  unfold nativeExteriorDerivativeAtChart realizeAlternatingExterior z
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.mul_apply]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  change g t (a q) • ExteriorAlgebra.map (chartOutLinear M p q).dualMap (nativeBasisWedge _ t) =
    algebraMap ℝ (EA (Module.Dual ℝ (TangentSpace IM q))) (g t (a q)) * e t q
  have he : e t q = ExteriorAlgebra.map (chartOutLinear M p q).dualMap (nativeBasisWedge _ t) :=
    localNativeWedgeSection_at M (n+1) p q hq t
  rw [he,Algebra.smul_def]

variable [MulAction Circle M]

theorem nativeExteriorDerivative_invariant (n : ℕ)
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (s : invariantForms IM M) (z : Circle) (p : M) :
    rotationPull IM M z p (nativeExteriorDerivative M n s.val (z • p)) =
      nativeExteriorDerivative M n s.val p := by
  let f : M → M := fun q => z • q
  have hs : (fun q => pullNativeExterior M f q (s.val (f q))) = s.val := funext (s.prop.2 z)
  have hQ := (chartNativeAlternating_smoothAt_of_germ M n (f p) (f p)
    (mem_extChartAt_source (f p)) s.val (s.prop.1 _)).differentiableAt (by simp)
  have he := nativeExteriorDerivativeAtChart_natural M n s.val f (hR z) p (f p) p
    (mem_extChartAt_source p) (mem_extChartAt_source (f p)) hQ
  rw [hs] at he
  exact he.symm

def invariantNativeExteriorDerivative (n : ℕ)
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (s : invariantForms IM M) : invariantForms IM M :=
  ⟨nativeExteriorDerivative M n s.val,nativeExteriorDerivative_germ M n s.val s.prop.1,
    nativeExteriorDerivative_invariant M n hR s⟩

theorem invariantNativeExteriorDerivative_degree (n : ℕ)
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (s : invariantForms IM M) :
    invariantNativeExteriorDerivative M n hR s ∈ formDegree IM M (invariantForms IM M) (n+1) :=
  fun p => nativeExteriorDerivativeAtChart_degree M n p p s.val

theorem chartNativeAlternating_of_invariantNativeExteriorDerivative (n : ℕ)
    (hR : ∀ z : Circle, ContMDiff IM IM 2 (fun q : M => z • q))
    (s : invariantForms IM M) (x : M) {q : E} (hq : q ∈ (extChartAt IM x).target) :
    chartNativeAlternating M (n+1) x (invariantNativeExteriorDerivative M n hR s).val q =
      extDeriv (chartNativeAlternating M n x s.val) q := by
  apply chartNativeAlternating_of_exteriorDerivativeAtChart M n x s.val hq
  let p := (extChartAt IM x).symm q
  have hp : p ∈ (extChartAt IM x).source := (extChartAt IM x).map_target hq
  have hd := (chartNativeAlternating_smoothAt_of_germ M n x p hp s.val (s.prop.1 p)).differentiableAt
    (by simp)
  exact nativeExteriorDerivativeAtChart_independent M n s.val p x p (mem_extChartAt_source p) hp hd

#print axioms chartNativeAlternating_smoothOn
#print axioms chartNativeExtDeriv_smoothOn
#print axioms chartNativeExtDeriv_coeff_smoothOn
#print axioms localModelCoframeSection_germ
#print axioms localModelCoframeSection_at
#print axioms localNativeWedgeSection_germ
#print axioms localNativeWedgeSection_at
#print axioms nativeExteriorDerivative_germ
#print axioms nativeExteriorDerivative_invariant
#print axioms invariantNativeExteriorDerivative_degree
#print axioms chartNativeAlternating_of_invariantNativeExteriorDerivative

end CannasHarness.HW23
