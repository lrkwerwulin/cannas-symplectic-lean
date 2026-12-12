import CannasHarness.Chapter28ActualOpenVectorInverseWindow
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow
open CannasHarness.Chapter28ActualOpenVectorInverseWindow

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iᴹ" => 𝓘(ℝ,E)

/-- Actual native chart as an open partial C∞ diffeomorphism, with
the original unmodified Mathlib atlas and literal inverse. -/
def actualNativePartialChart (x : M) : PartialDiffeomorph Iᴹ Iᴹ M E ∞ where
  toPartialEquiv := (chartAt E x).toPartialEquiv
  open_source := (chartAt E x).open_source
  open_target := (chartAt E x).open_target
  contMDiffOn_toFun := contMDiffOn_chart
  contMDiffOn_invFun := contMDiffOn_chart_symm

variable {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "Iᴺ" => 𝓘(ℝ,F)

/-- Native real boundaryless inverse theorem with an explicit open
original domain and actual invertible manifold differential. The
output is an actual partial diffeomorphism, not a supplied chart
or an inverse just at the point. -/
theorem exists_actualNativePartialDiffeomorph_of_jet
    (f : M→N) (U : Set M) (hU : IsOpen U) (hf : ContMDiffOn Iᴹ Iᴺ ∞ f U)
    (p : M) (hp : p∈U) (A : E≃L[ℝ]F)
    (hA : HasMFDerivAt Iᴹ Iᴺ f p (A : E→L[ℝ]F)) :
    ∃ C : PartialDiffeomorph Iᴹ Iᴺ M N ∞,p∈C.source ∧ C.source⊆U ∧ EqOn f C C.source := by
  let C := actualNativePartialChart (E:=E) (M:=M) p
  let T := actualNativePartialChart (E:=F) (M:=N) (f p)
  let Q : Set M := C.source ∩ (U ∩ f ⁻¹' T.source)
  have hQ : IsOpen Q := C.open_source.inter (hf.continuousOn.isOpen_inter_preimage hU T.open_source)
  have hpc : p∈C.source := mem_chart_source E p
  have hpt : f p∈T.source := mem_chart_source F (f p)
  have hpQ : p∈Q := ⟨hpc,hp,hpt⟩
  let V := C '' Q
  have hV : IsOpen V := C.toOpenPartialHomeomorph.isOpen_image_of_subset_source hQ inter_subset_left
  have hxV : C p∈V := ⟨p,hpQ,rfl⟩
  have hVT : V⊆C.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact C.map_source hy.1
  have hBack (z : E) (hz : z∈V) : C.symm z∈Q := by
    obtain ⟨y,hy,rfl⟩ := hz
    have h : C.symm (C y)=y := C.left_inv hy.1
    exact (congrArg (fun z : M↦z∈Q) h).mpr hy
  let g : E→F := T ∘ f ∘ C.symm
  have hSmooth : ContMDiffOn Iᴹ Iᴺ ∞ g V :=
    T.contMDiffOn_toFun.comp (hf.comp (C.contMDiffOn_invFun.mono hVT)
      (fun z hz↦(hBack z hz).2.1)) (fun z hz↦(hBack z hz).2.2)
  have hDiff : (fderiv ℝ g (C p) : E→L[ℝ]F)=(A:E→L[ℝ]F) := by
    have hd : (mfderiv Iᴹ Iᴺ f p : E→L[ℝ]F)=(A:E→L[ℝ]F) := hA.mfderiv
    unfold mfderiv at hd
    rw [if_pos hA.mdifferentiableAt] at hd
    change (fderivWithin ℝ g (range (fun x : E↦x)) (C p) : E→L[ℝ]F)=(A:E→L[ℝ]F) at hd
    have hr : range (fun x : E↦x)=(univ:Set E) := range_eq_univ.mpr surjective_id
    rwa [hr,fderivWithin_univ] at hd
  have hD0 : DifferentiableAt ℝ g (C p) :=
    (hSmooth.contDiffOn.contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)
  have hD : HasFDerivAt g (A : E→L[ℝ]F) (C p) := hDiff ▸ hD0.hasFDerivAt
  obtain ⟨B,hB,hSmall,hBg⟩ := exists_actualOpenVectorPartialDiffeomorph g V hV hSmooth.contDiffOn
    (C p) hxV A hD
  have hVal : B (C p)=T (f p) := (hBg hB).symm.trans
    (congrArg (fun y : M↦T (f y)) (C.left_inv hpc))
  have hZ : B (C p)∈T.target := hVal.symm ▸ T.map_source hpt
  let D := (C.trans B).trans T.symm
  refine ⟨D,⟨⟨hpc,hB⟩,hZ⟩,?_,?_⟩
  · intro y hy
    have hs := hBack (C y) (hSmall hy.1.2)
    have he : C.symm (C y)=y := C.left_inv hy.1.1
    exact ((congrArg (fun z : M↦z∈Q) he).mp hs).2.1
  · intro y hy
    have hyC : y∈C.source := hy.1.1
    have hyB : C y∈B.source := hy.1.2
    have hY : B (C y)=T (f y) := (hBg hyB).symm.trans
      (congrArg (fun z : M↦T (f z)) (C.left_inv hyC))
    have hbq := hBack (C y) (hSmall hyB)
    have he : C.symm (C y)=y := C.left_inv hyC
    have hS : f y∈T.source := ((congrArg (fun z : M↦z∈Q) he).mp hbq).2.2
    change f y=T.symm (B (C y))
    exact (T.left_inv hS).symm.trans (congrArg (fun z : F↦T.symm z) hY.symm)

end CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow
