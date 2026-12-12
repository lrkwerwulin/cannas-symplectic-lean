import CannasHarness.Chapter28ActualBasicFormDescent
import CannasHarness.Chapter06LocalFormTransport

/-! Genuine native regularity/closedness of basic descent. Smooth local
sections are DERIVED from the actual uniform associated tube. Arbitrary
choices defining coefficients are never claimed smooth themselves. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28BasicDescentRegularity
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06LocalFormTransport
open CannasHarness.Smooth.Ch06NativeCartan
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualQuotientLocalSections
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28ActualBasicFormDescent

section NativeLocalChain
variable {E F V X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
  [TopologicalSpace Z] [ChartedSpace V Z]
variable {k : ℕ}
/-- Heterogeneous point-local native tensor chain rule, with actual
source and target tangent models rather than same-manifold substitution. -/
theorem tensor_pullback_comp_at (f : X → Y) (g : Y → Z) (A : Form V Z k) (x : X)
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x)
    (hg : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,V) g (f x)) :
    Form.pullback (E := E) (F := F) f (Form.pullback (E := F) (F := V) g A) x = Form.pullback (E := E) (F := V) (g ∘ f) A x := by
  unfold Form.pullback
  rw [mfderiv_comp x hg hf]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl
end NativeLocalChain

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (T : ActualTopologicalAssociatedTube ψ p C) (R : UniformOrbitProduct T)
local notation "IE" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,D×N)

local instance associatedSourceCharts : ChartedSpace (D×N) (G×normalOpen T) := associatedSourceChartedSpace T

include R in
/-- An actual open section window, extended only for tensor notation;
it is genuinely smooth on that window and πs=id there. -/
theorem exists_actual_section_window (q : TubeQuotient T) :
    letI := tubeChartedSpace T
    ∃ (U : TopologicalSpace.Opens (TubeQuotient T)), q ∈ U ∧
      ∃ s : TubeQuotient T → G × normalOpen T,
        ContMDiffOn IE IS ∞ s U ∧ ∀ x∈U, tubeProjection T (s x) = x := by
  classical
  letI := tubeChartedSpace T
  let z := selectedRepresentative T q
  obtain ⟨U,hz,s,hs,_,hr⟩ := quotientProjection_has_local_sections R z
  have hsSelf : ContMDiff IE IS ∞ s := by simpa only [modelWithCornersSelf_prod] using hs
  have hq : q ∈ U := (selectedRepresentative_projection T q) ▸ hz
  let f : TubeQuotient T → G × normalOpen T := fun x ↦ if hx : x∈U then s ⟨x,hx⟩ else z
  have hRestr : (fun x : U ↦ f x.val) = s := by funext x; exact dif_pos x.property
  have hf : ContMDiffOn IE IS ∞ f U := by
    intro x hx
    have hAt : ContMDiffAt IE IS ∞ f x := by
      apply (contMDiffAt_subtype_iff (U := U) (x := ⟨x,hx⟩)).mp
      rw [hRestr]
      exact hsSelf.contMDiffAt
    exact hAt.contMDiffWithinAt
  refine ⟨U,hq,f,hf,?_⟩
  intro x hx
  exact (congrArg (tubeProjection T) (dif_pos hx)).trans (hr ⟨x,hx⟩)

/-- The ACTUALLY CONSTRUCTED downstairs tensor is locally the native
pullback by every actual smooth right section, independent of choices. -/
theorem descendedTensor_section_value
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (U : TopologicalSpace.Opens (TubeQuotient T)) (s : TubeQuotient T → G × normalOpen T)
    (hs : letI := tubeChartedSpace T; ContMDiffOn IE IS ∞ s U)
    (hr : ∀ x∈U, tubeProjection T (s x) = x) (q : TubeQuotient T) (hq : q∈U) :
    letI := tubeChartedSpace T
    descendedTensor T R omega q = Form.pullback (E := E) s omega q := by
  letI := tubeChartedSpace T
  have hsAt := (hs q hq).contMDiffAt (U.isOpen.mem_nhds hq)
  have he : (tubeProjection T ∘ s) =ᶠ[𝓝 q] id := Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hq) hr
  have hd := he.mfderiv_eq (I := IE) (I' := IE)
  rw [mfderiv_comp q ((native_projection_smooth T).mdifferentiableAt (by simp))
    (hsAt.mdifferentiableAt (by simp)),mfderiv_id] at hd
  apply ContinuousAlternatingMap.ext
  intro vs
  have hB := congrFun (descendedTensor_pullback T R omega hBasic) (s q)
  have hh := congrArg (fun A : (D×N) [⋀^Fin 2]→L[ℝ] ℝ ↦
    A (fun i ↦ (mfderiv IE IS s q : E →L[ℝ] (D×N)) (vs i))) hB
  change descendedTensor T R omega (tubeProjection T (s q))
    (fun i ↦ ((mfderiv IS IE (tubeProjection T) (s q) : (D×N) →L[ℝ] E).comp
      (mfderiv IE IS s q : E →L[ℝ] (D×N))) (vs i)) =
      omega (s q) (fun i ↦ (mfderiv IE IS s q : E →L[ℝ] (D×N)) (vs i)) at hh
  rw [hr q hq,hd] at hh
  exact hh

section FiniteNative
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
local instance associatedSourceManifold : IsManifold IS ∞ (G×normalOpen T) := by
  have hProd : IsManifold ((𝓘(ℝ,D)).prod 𝓘(ℝ,N)) ∞ (G×normalOpen T) := inferInstance
  convert! hProd using 1
  exact modelWithCornersSelf_prod

/-- Actual native C∞ downstairs, derived by its true section expressions
in every native chart; no regularity of selected representatives/lifts assumed. -/
theorem descendedTensor_smooth
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (hOmega : Form.IsSmoothOn omega univ) :
    letI := tubeChartedSpace T
    Form.IsSmooth (descendedTensor T R omega) := by
  letI := tubeChartedSpace T
  haveI := tube_isManifold T
  intro b y hy
  let c := chartAt E b
  obtain ⟨U,hU,s,hs,hr⟩ := exists_actual_section_window T R (c.symm y)
  let S := c.target ∩ c.symm ⁻¹' U
  have hS : IsOpen S := c.isOpen_inter_preimage_symm U.isOpen
  have hyS : y∈S := ⟨hy,hU⟩
  have hc : ContMDiffOn IE IE ∞ c.symm c.target := contMDiffOn_chart_symm
  have hf : ContMDiffOn IE IS ∞ (s ∘ c.symm) S :=
    hs.comp (hc.mono inter_subset_left) (fun _ hz ↦ hz.2)
  have hSmooth := model_pullback_smoothOn (s ∘ c.symm) hS hf omega isOpen_univ hOmega (fun _ _ ↦ mem_univ _)
  have heq : EqOn (Form.inChart (descendedTensor T R omega) b)
      (Form.pullback (E := E) (s ∘ c.symm) omega) S := by
    intro z hz
    have hsAt := (hs _ hz.2).contMDiffAt (U.isOpen.mem_nhds hz.2)
    have hcAt := ((hc z hz.1).contMDiffAt (c.open_target.mem_nhds hz.1)).mdifferentiableAt (by simp)
    calc
      Form.inChart (descendedTensor T R omega) b z =
          Form.pullback (E := E) c.symm (Form.pullback (E := E) s omega) z := by
        change (descendedTensor T R omega (c.symm z)).compContinuousLinearMap (mfderiv IE IE c.symm z) = _
        exact congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦ A.compContinuousLinearMap (mfderiv IE IE c.symm z))
          (descendedTensor_section_value T R omega hBasic U s hs hr _ hz.2)
      _ = _ := tensor_pullback_comp_at c.symm s omega z hcAt (hsAt.mdifferentiableAt (by simp))
  exact ((hSmooth.congr heq) y hyS).contDiffAt (hS.mem_nhds hyS) |>.contDiffWithinAt

omit [FiniteDimensional ℝ E] in
/-- Native exterior vanishing from a genuine source closed form, by
local section naturality, not an asserted descended closedness witness. -/
theorem descendedTensor_exterior_zero
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (hOmega : Form.IsSmoothOn omega univ) (hClosed : Form.IsClosed omega) (q : TubeQuotient T) :
    letI := tubeChartedSpace T
    Form.exteriorDerivative (descendedTensor T R omega) q = 0 := by
  letI := tubeChartedSpace T
  haveI := tube_isManifold T
  obtain ⟨U,hq,s,hs,hr⟩ := exists_actual_section_window T R q
  let c := chartAt E q
  let S := c.target ∩ c.symm ⁻¹' U
  have hS : IsOpen S := c.isOpen_inter_preimage_symm U.isOpen
  have hy : c q∈S := by
    refine ⟨c.map_source (mem_chart_source E q),?_⟩
    change c.symm (c q)∈U
    rw [c.left_inv (mem_chart_source E q)]
    exact hq
  have hNear : Form.inChart (E := E) (descendedTensor T R omega) q =ᶠ[𝓝 (c q)]
      (Form.pullback (E := E) s omega).inChart q := by
    filter_upwards [hS.mem_nhds hy] with y hy
    exact congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦ A.compContinuousLinearMap (mfderiv IE IE c.symm y))
      (descendedTensor_section_value T R omega hBasic U s hs hr _ hy.2)
  rw [exterior_at_base,hNear.extDeriv_eq,← exterior_at_base]
  have hNat := exterior_pullback_local s U.isOpen hs omega isOpen_univ hOmega
    (fun _ _ ↦ mem_univ _) q hq
  have hZero : Form.exteriorDerivative (E := D×N) omega (s q) = 0 := by
    dsimp only [Form.exteriorDerivative]
    rw [hClosed (s q) (chartAt (D×N) (s q) (s q))
      ((chartAt (D×N) (s q)).map_source (mem_chart_source (D×N) (s q)))]
    apply ContinuousAlternatingMap.ext
    intro vs
    rfl
  rw [hNat,hZero]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl

/-- Full archived chartwise closedness, not merely a base-chart equation. -/
theorem descendedTensor_closed
    (omega : (G × normalOpen T) → (D × N) [⋀^Fin 2]→L[ℝ] ℝ) (hBasic : NativeBasicTwo T omega)
    (hOmega : Form.IsSmoothOn omega univ) (hClosed : Form.IsClosed omega) :
    letI := tubeChartedSpace T
    Form.IsClosed (descendedTensor T R omega) := by
  letI := tubeChartedSpace T
  haveI := tube_isManifold T
  have hs := descendedTensor_smooth T R omega hBasic hOmega
  have he : Form.exteriorDerivative (descendedTensor T R omega) = 0 :=
    funext (descendedTensor_exterior_zero T R omega hBasic hOmega hClosed)
  intro b y hy
  rw [← exteriorDerivative_inChart (descendedTensor T R omega) hs b y hy,he]
  apply ContinuousAlternatingMap.ext
  intro vs
  rfl
end FiniteNative
end CannasHarness.Chapter28BasicDescentRegularity
