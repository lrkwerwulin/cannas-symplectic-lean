import CannasHarness.Chapter30ActualRegularLevelKernelCurves
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! A genuine local smooth vector field normalized by the actual scalar
moment derivative. Use the derivative of a real chart inverse and
smoothness of the bundled native tangent map, not model coordinates
pretending to be a global tangent section. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17500000

noncomputable section
open Set Function Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold Bundle
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27ActualRegularLeaf

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A native scalar submersion point has an actual open neighborhood
with a native smooth tangent section V such that dμ(V)=1 there.
No auxiliary gradient, metric, or ambient extension is assumed. -/
theorem actual_native_local_normalized_moment_field
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (p : M)
    (hp : Surjective (show E →L[ℝ] ℝ from mfderiv IE IR μ p)) :
    ∃ (U : Set M) (V : (q : M) → TangentSpace IE q),
      IsOpen U ∧ p∈U ∧
      ContMDiffOn IE (IE).tangent ∞ (fun q => (⟨q,V q⟩ : TangentBundle IE M)) U ∧
      ∀ q∈U, (show E →L[ℝ] ℝ from mfderiv IE IR μ q) (V q)=1 := by
  let φ := extChartAt IE p
  let x := φ p
  let f : E → ℝ := μ ∘ φ.symm
  obtain ⟨v,hv⟩ := hp 1
  have hpSrc : p∈φ.source := mem_extChartAt_source p
  have hx : x∈φ.target := φ.map_source hpSrc
  have hOp : IsOpen φ.target := isOpen_extChartAt_target p
  have hInvS : ContMDiffOn IE IE ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hf : ContDiffOn ℝ ∞ f φ.target := (hμ.comp_contMDiffOn hInvS).contDiffOn
  let d : E → ℝ := fun y => fderiv ℝ f y v
  have hd : ContDiffOn ℝ ∞ d φ.target :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hOp).mp hf).2.clm_apply contDiffOn_const
  have hx1 : d x=1 :=
    (congrArg (fun L : E →L[ℝ] ℝ => L v)
      (actual_extChart_inverse_derivative_at_center μ hμ p).fderiv).trans hv
  let W : Set E := φ.target ∩ d ⁻¹' ({0} : Set ℝ)ᶜ
  have hW : IsOpen W := hd.continuousOn.isOpen_inter_preimage hOp isClosed_singleton.isOpen_compl
  have hxW : x∈W := ⟨hx,by
    change d x≠0
    rw [hx1]
    exact one_ne_zero⟩
  let b : E → E := fun y => (d y)⁻¹ • v
  have hb : ContDiffOn ℝ ∞ b W :=
    (((hd.mono inter_subset_left).inv (fun _ h => h.2)).smul contDiffOn_const)
  let U : Set M := φ.source ∩ φ ⁻¹' W
  have hU : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hW
  have hpU : p∈U := ⟨hpSrc,hxW⟩
  let P : E → TangentBundle IE E := fun y => ⟨y,b y⟩
  let Q : E → ModelProd E E := fun y => (y,b y)
  have hPair : ContMDiffOn IE (IE).tangent ∞ Q W := by
    change ContMDiffOn IE ((IE).prod IE) ∞ Q W
    rw [← modelWithCornersSelf_prod]
    exact (contDiffOn_id.prodMk hb).contMDiffOn
  have hS : ContMDiff (IE).tangent (IE).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IE).symm : ModelProd E E → TangentBundle IE E) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  have hP : ContMDiffOn IE (IE).tangent ∞ P W := by
    change ContMDiffOn IE (IE).tangent ∞ ((tangentBundleModelSpaceHomeomorph IE).symm ∘ Q) W
    exact hS.comp_contMDiffOn hPair
  let T := tangentMapWithin IE IE φ.symm φ.target
  have ht : ContMDiffOn (IE).tangent (IE).tangent ∞ T
      (Bundle.TotalSpace.proj ⁻¹' φ.target) :=
    hInvS.contMDiffOn_tangentMapWithin (by simp) hOp.uniqueMDiffOn
  have hforward : ContMDiffOn IE IE ∞ φ U := by
    apply (contMDiffOn_extChartAt (I:=IE) (x:=p)).mono
    intro q hq
    simpa only [φ,extChartAt_source] using hq.1
  let V : (q : M) → TangentSpace IE q := fun q =>
    (show E →L[ℝ] E from mfderiv IE IE φ.symm (φ q)) (b (φ q))
  have hOn : ContMDiffOn IE (IE).tangent ∞ (fun q => (⟨q,V q⟩ : TangentBundle IE M)) U := by
    have h := ht.comp (hP.comp hforward (fun _ hq => hq.2))
      (show MapsTo (P ∘ φ) U (Bundle.TotalSpace.proj ⁻¹' φ.target) from fun _ hq => hq.2.1)
    refine h.congr ?_
    intro q hq
    have hy : φ q∈φ.target := hq.2.1
    have hD := ((hInvS (φ q) hy).contMDiffAt (hOp.mem_nhds hy)).mdifferentiableAt (by simp)
    have hEq : φ.symm (φ q)=q := φ.left_inv hq.1
    change (⟨q,V q⟩ : TangentBundle IE M)=T (P (φ q))
    dsimp only [T]
    have hD' : UniqueMDiffWithinAt IE φ.target (φ q) := hOp.uniqueMDiffOn _ hy
    rw [tangentMapWithin_eq_tangentMap hD' hD]
    exact Bundle.TotalSpace.ext hEq.symm HEq.rfl
  refine ⟨U,V,hU,hpU,hOn,?_⟩
  intro q hq
  let y := φ q
  have hy : y∈φ.target := hq.2.1
  have hyN : d y≠0 := hq.2.2
  have hEq : φ.symm y=q := φ.left_inv hq.1
  have hD := ((hInvS y hy).contMDiffAt (hOp.mem_nhds hy)).mdifferentiableAt (by simp)
  let A : E →L[ℝ] ℝ := mfderiv IE IR μ q
  let A₁ : E →L[ℝ] ℝ := mfderiv IE IR μ (φ.symm y)
  let C : E →L[ℝ] E := mfderiv IE IE φ.symm y
  have hA : A₁=A := congrArg (fun q₁ : M => (show E →L[ℝ] ℝ from mfderiv IE IR μ q₁)) hEq
  have hDer : fderiv ℝ f y=A₁.comp C := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y (hμ.mdifferentiableAt (by simp)) hD
  have hE : A.comp C=fderiv ℝ f y :=
    (congrArg (fun F : E →L[ℝ] ℝ => F.comp C) hA).symm.trans hDer.symm
  have hEval := congrArg (fun F : E →L[ℝ] ℝ => F (b y)) hE
  change A (V q)=1
  change A (V q)=fderiv ℝ f y (b y) at hEval
  rw [hEval]
  change fderiv ℝ f y ((d y)⁻¹ • v)=1
  rw [map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ hyN

#print axioms actual_native_local_normalized_moment_field
end CannasHarness.Smooth.Ch30ActualCircleCoupling
