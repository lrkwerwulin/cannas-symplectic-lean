import CannasHarness.Chapter11HoferNativeObservedPositiveEndReturn
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Actual bundle-continuous evaluation of smooth forms on
continuous families of native tangent vectors over the same base.
The observed flow derivative is continuous by the true tangent
map of the smooth observation composed with the native flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5100000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Manifold Bundle
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch16LocalExteriorCalculus Ch27NativeCompactFlow
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => ModelWithCorners.prod IE IR
local notation "TB" => TangentBundle IE M

/-- A smooth actual alternating form evaluated on any finite
continuous family of genuine tangent sections is continuous. -/
theorem native_form_bundle_family_evaluation_continuous
    {X : Type*} [TopologicalSpace X] {k : ℕ}
    (β : Form E M k) (hβ : β.IsSmooth)
    (p : X→M) (hp : Continuous p) (v : X→Fin k→E)
    (hv : ∀ i,Continuous (fun x : X=>(⟨p x,v x i⟩ : TB))) :
    Continuous (fun x : X=>β (p x) (v x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let y := p x
  let c := chartAt E y
  let e := trivializationAt E (TangentSpace IE) y
  let U := p ⁻¹' c.source
  let q := fun i (a : X)=>(⟨p a,v a i⟩ : TB)
  let w := fun (a : X) i=>(e (q i a)).2
  have hO : IsOpen U := c.open_source.preimage hp
  have hx : x∈U := mem_chart_source E y
  have hB : ContinuousOn (fun a : X=>c (p a)) U :=
    c.continuousOn.comp hp.continuousOn (fun _ ha=>ha)
  have hCoef : ContinuousOn (fun a : X=>β.inChart y (c (p a))) U :=
    (hβ y).continuousOn.comp hB (fun _ ha=>c.map_source ha)
  have hW : ContinuousOn w U := by
    apply continuousOn_pi.mpr
    intro i
    have hQ : Continuous (q i) := hv i
    exact (e.continuousOn.comp hQ.continuousOn (fun a ha=>
      show q i a∈e.source by
        rw [TangentBundle.trivializationAt_source (I:=IE) y]
        exact ha)).snd
  have hEv : ContinuousOn (fun a : X=>(β.inChart y (c (p a))) (w a)) U :=
    fun a ha=>(hCoef a ha).eval (hW a ha)
  have hEq (a : X) (ha : a∈U) :
      β (p a) (v a)=(β.inChart y (c (p a))) (w a) := by
    let z := p a
    have hz : z∈c.source := ha
    let D : E→L[ℝ]E := mfderiv IE IE c z
    let Di : E→L[ℝ]E := mfderiv IE IE c.symm (c z)
    have hVec (i : Fin k) : w a i=D (v a i) := by
      change (trivializationAt E (TangentSpace IE) y (⟨z,v a i⟩ : TB)).2 =
        (show E→L[ℝ]E from mfderiv IE IE (chartAt E y) z) (v a i)
      have hDiff := (mdifferentiable_chart (I:=IE) y).mdifferentiableAt hz
      rw [TangentBundle.trivializationAt_apply,mfderiv,if_pos hDiff]
      rfl
    have hDi : Di.comp D=ContinuousLinearMap.id ℝ E :=
      (mdifferentiable_chart (I:=IE) y).symm_comp_deriv hz
    change β z (v a)=β (c.symm (c z)) (fun i=>Di (w a i))
    rw [c.left_inv hz]
    congr 1
    funext i
    rw [hVec]
    exact (congrArg (fun L : E→L[ℝ]E=>L (v a i)) hDi).symm
  exact ((hEv.congr hEq) x hx).continuousAt (hO.mem_nhds hx)

def nativeHorizontalCovectorValue (α : Form E M 1) (w : TB) : ℝ :=
  Form.eval₁ α w.proj w.2

def nativeHorizontalJQuadratic (α : Form E M 1) (J : M→E→L[ℝ]E) (w : TB) : ℝ :=
  Form.eval₂ (Form.exteriorDerivative α) w.proj w.2 (J w.proj w.2)

theorem native_horizontal_covector_value_continuous (α : Form E M 1) (hα : α.IsSmooth) :
    Continuous (nativeHorizontalCovectorValue α) := by
  let v := fun w : TB=>(![w.2] : Fin 1→E)
  have hv (i : Fin 1) : Continuous (fun w : TB=>(⟨w.proj,v w i⟩ : TB)) := by
    fin_cases i
    exact continuous_id
  exact native_form_bundle_family_evaluation_continuous α hα (fun w : TB=>w.proj)
    (FiberBundle.continuous_proj E (TangentSpace IE)) v hv

theorem native_horizontal_J_quadratic_continuous (α : Form E M 1) (hα : α.IsSmooth)
    (J : M→E→L[ℝ]E) (hJ : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB))) :
    Continuous (nativeHorizontalJQuadratic α J) := by
  let v := fun w : TB=>(![w.2,J w.proj w.2] : Fin 2→E)
  have hv (i : Fin 2) : Continuous (fun w : TB=>(⟨w.proj,v w i⟩ : TB)) := by
    fin_cases i
    · exact continuous_id
    · exact hJ
  exact native_form_bundle_family_evaluation_continuous _ (exteriorDerivative_isSmooth α hα)
    (fun w : TB=>w.proj) (FiberBundle.continuous_proj E (TangentSpace IE)) v hv

def nativeObservedFlowVectorNorm (R : SmoothVectorField E M) (Φ : ActualNativeCompleteFlow R)
    (j : M→V) (L : ℝ) (z : TB×ℝ) : ℝ :=
  let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV (j∘Φ.eval) (z.1.proj,-L*z.2)
  ‖D (z.1.2,0)‖

/-- The exact norm of a true transported tangent input is
continuous in the native total tangent space and actual time. -/
theorem native_observed_flow_vector_norm_continuous
    (R : SmoothVectorField E M) (Φ : ActualNativeCompleteFlow R) (hΦ : ContMDiff IT IE ∞ Φ.eval)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (L : ℝ) :
    Continuous (nativeObservedFlowVectorNorm R Φ j L) := by
  let c : TB×ℝ→TangentBundle IR ℝ := fun z=>⟨-L*z.2,0⟩
  let emb : TB×ℝ→TangentBundle IT (M×ℝ) :=
    (equivTangentBundleProd IE M IR ℝ).symm ∘ fun z=>(z.1,c z)
  have hc : Continuous c := by
    have h : Continuous (fun z : TB×ℝ=>(-L*z.2,(0:ℝ))) :=
      (continuous_const.mul continuous_snd).prodMk continuous_const
    exact (tangentBundleModelSpaceHomeomorph IR).symm.continuous.comp h
  have he : ContMDiff ((IE).tangent.prod (IR).tangent) ((IT).tangent) 1
      (equivTangentBundleProd IE M IR ℝ).symm := contMDiff_equivTangentBundleProd_symm
  have hE : Continuous emb := he.continuous.comp (continuous_fst.prodMk hc)
  have hObs : ContMDiff IT IV (1:ℕ∞ω) (j∘Φ.eval) := (hj.comp hΦ).of_le (by simp)
  have hT := hObs.continuous_tangentMap le_rfl
  exact ((tangentBundleModelSpaceHomeomorph IV).continuous.comp (hT.comp hE)).snd.norm

#print axioms native_form_bundle_family_evaluation_continuous
#print axioms native_horizontal_J_quadratic_continuous
#print axioms native_observed_flow_vector_norm_continuous
end CannasHarness.Smooth.Ch11HoferEnergy
