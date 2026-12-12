import CannasHarness.Chapter18ActualStarRadialCovectorPrimitive
import CannasHarness.CodexAIGCChapter01Manifold

/-! Exact native one-form readout and the radial primitive in a
genuine open chart patch. The covector derivative symmetry comes
from the actual original exterior derivative, not a supplied curl
equation. Native inverse chart derivatives recover the literal
ambient tangent argument. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18RadialPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Cov" => (E→L[ℝ]ℝ)
local notation "One" => (E [⋀^Fin 1]→L[ℝ]ℝ)

def nativeOneFormCovectorReadout : One→L[ℝ]Cov :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0:Fin 1) : Cov ≃ₗᵢ[ℝ] One).symm.toLinearIsometry.toContinuousLinearMap

def nativeOneFormCovector (A : E→One) : E→Cov :=
  fun y => nativeOneFormCovectorReadout (A y)

theorem nativeOneFormCovector_eval (A : E→One) (y u : E) :
    nativeOneFormCovector A y u=A y ![u] := by
  change A y (fun _ : Fin 1 => u)=A y ![u]
  congr 1
  funext i
  fin_cases i
  rfl

theorem actual_closed_one_form_covector_derivative_symmetric
    (A : E→One) (y : E) (hA : DifferentiableAt ℝ A y) (hC : extDeriv A y=0) (u v : E) :
    fderiv ℝ (nativeOneFormCovector A) y u v=fderiv ℝ (nativeOneFormCovector A) y v u := by
  let D := nativeOneFormCovector A
  have hD : DifferentiableAt ℝ D y := (nativeOneFormCovectorReadout (E:=E)).differentiableAt.comp y hA
  have hStep (a b : E) :
      fderiv ℝ (fun z => A z ![b]) y a=fderiv ℝ D y a b := by
    let L : Cov→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ b
    have he : (fun z => A z ![b])=L ∘ D := funext (fun z => (nativeOneFormCovector_eval A z b).symm)
    rw [he]
    exact DFunLike.congr_fun (L.hasFDerivAt.comp y hD.hasFDerivAt).fderiv a
  have hE : extDeriv A y ![u,v] =
      fderiv ℝ (fun z => A z ![v]) y u - fderiv ℝ (fun z => A z ![u]) y v := by
    rw [extDeriv_apply hA,Fin.sum_univ_two]
    have h0 : (0 : Fin 2).removeNth (![u,v] : Fin 2→E) = ![v] := by
      funext i
      fin_cases i
      rfl
    have h1 : (1 : Fin 2).removeNth (![u,v] : Fin 2→E) = ![u] := by
      funext i
      fin_cases i
      rfl
    simp only [h0,h1,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.val_zero,Fin.val_one,
      pow_zero,pow_one,one_smul,neg_smul,sub_eq_add_neg]
  rw [hC,hStep u v,hStep v u] at hE
  change (0:ℝ)=_ at hE
  change fderiv ℝ D y u v=fderiv ℝ D y v u
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold IE ∞ M] [NormedSpace ℝ E] in
def actualStarRadialNativeChartPatch (p : M) (U : Set E) : Set M :=
  (chartAt E p).source ∩ (chartAt E p) ⁻¹' U

omit [IsManifold IE ∞ M] [NormedSpace ℝ E] in
theorem actual_star_radial_native_chart_patch_open (p : M) (U : Set E) (hU : IsOpen U) :
    IsOpen (actualStarRadialNativeChartPatch p U) :=
  (chartAt E p).isOpen_inter_preimage hU

/-- The literal scalar chart formula, defined everywhere in Lean
but only asserted smooth and exact on the genuine open patch. -/
def nativeClosedOneFormRadialPrimitive (a : Form E M 1) (p : M) (y0 : E) (x : M) : ℝ :=
  starRadialPotential (nativeOneFormCovector (Form.inChart a p)) y0 ((chartAt E p) x)

private theorem actual_inverse_chart_jet_on_source (p x : M) (hx : x∈(chartAt E p).source) :
    (mfderiv IE IE (chartAt E p).symm ((chartAt E p) x) : E→L[ℝ]E).comp
      (mfderiv IE IE (chartAt E p) x) = ContinuousLinearMap.id ℝ E := by
  let c := chartAt E p
  let y := c x
  have hy : y∈c.target := c.map_source hx
  have hc := mdifferentiable_chart (I:=IE) p
  have he : c.symm ∘ c =ᶠ[𝓝 x] (id : M→M) := by
    filter_upwards [c.open_source.mem_nhds hx] with z hz
    exact c.left_inv hz
  have h := mfderiv_comp (f:=c) (g:=c.symm) x
    (hc.mdifferentiableAt_symm hy) (hc.mdifferentiableAt hx)
  rw [he.mfderiv_eq (I:=IE) (I':=IE),mfderiv_id] at h
  exact h.symm

variable [FiniteDimensional ℝ E]

theorem actual_closed_one_form_has_native_star_radial_primitive
    (a : Form E M 1) (haS : Form.IsSmooth a) (haC : Form.IsClosed a)
    (p : M) (y0 : E) {U : Set E} (hU : IsOpen U) (hStar : StarConvex ℝ y0 U)
    (hSub : U⊆(chartAt E p).target) (hy0 : y0∈U) :
    ContMDiffOn IE IR ∞ (nativeClosedOneFormRadialPrimitive a p y0) (actualStarRadialNativeChartPatch p U) ∧
      nativeClosedOneFormRadialPrimitive a p y0 ((chartAt E p).symm y0)=0 ∧
      ∀ x∈actualStarRadialNativeChartPatch p U, ∀ v : TangentSpace IE x,
        mfderiv IE IR (nativeClosedOneFormRadialPrimitive a p y0) x v=a x ![v] := by
  let c := chartAt E p
  let E1 := Form.inChart a p
  let A := nativeOneFormCovector E1
  let K := starRadialPotential A y0
  have hA : ContDiffOn ℝ ∞ A U := by
    change ContDiffOn ℝ ∞ (nativeOneFormCovectorReadout (E:=E) ∘ E1) U
    exact (nativeOneFormCovectorReadout (E:=E)).contDiff.comp_contDiffOn ((haS p).mono hSub)
  have hSym (y : E) (hy : y∈U) (u v : E) :
      fderiv ℝ A y u v=fderiv ℝ A y v u := by
    have hD := ((haS p).contDiffAt (c.open_target.mem_nhds (hSub hy))).differentiableAt (by simp)
    have hC := haC p y (hSub hy)
    rw [extDerivWithin,fderivWithin_of_mem_nhds (c.open_target.mem_nhds (hSub hy))] at hC
    exact actual_closed_one_form_covector_derivative_symmetric E1 y hD hC u v
  obtain ⟨hKS,hK0,hKD⟩ := actual_star_radial_potential_smooth_and_normalized A y0 hU hStar hA hSym
  have hcS : ContMDiffOn IE IE ∞ c (actualStarRadialNativeChartPatch p U) :=
    (contMDiffOn_chart (I:=IE) (x:=p)).mono inter_subset_left
  refine ⟨hKS.contMDiffOn.comp hcS (fun _ hx => hx.2),?_,?_⟩
  · change K (c (c.symm y0))=0
    rw [c.right_inv (hSub hy0)]
    exact hK0
  · intro x hx v
    let y := c x
    let B : E→L[ℝ]E := mfderiv IE IE c.symm y
    let D : E→L[ℝ]E := mfderiv IE IE c x
    have hx' : x∈c.source := hx.1
    have hy' : y∈U := hx.2
    have hBD : B.comp D=ContinuousLinearMap.id ℝ E := actual_inverse_chart_jet_on_source p x hx'
    have hEqK : mfderiv IE IR K y=A y := by
      rw [mfderiv_eq_fderiv,(hKD y hy').fderiv]
    have hChain := mfderiv_comp (f:=c) (g:=K) x
      (hKD y hy').differentiableAt.mdifferentiableAt
      ((mdifferentiable_chart (I:=IE) p).mdifferentiableAt hx')
    rw [hEqK] at hChain
    have hv : B ∘ (![D v] : Fin 1→E)=![v] := by
      funext i
      fin_cases i
      exact DFunLike.congr_fun hBD v
    change mfderiv IE IR (K ∘ c) x v=a x ![v]
    calc
      _ = A y (D v) := DFunLike.congr_fun hChain v
      _ = E1 y ![D v] := nativeOneFormCovector_eval E1 y (D v)
      _ = a x ![v] := by
        change a (c.symm y) (B ∘ (![D v] : Fin 1→E))=a x ![v]
        rw [c.left_inv hx',hv]

#print axioms nativeOneFormCovector_eval
#print axioms actual_closed_one_form_covector_derivative_symmetric
#print axioms actual_star_radial_native_chart_patch_open
#print axioms actual_closed_one_form_has_native_star_radial_primitive
end CannasHarness.Smooth.Ch18RadialPrimitive
