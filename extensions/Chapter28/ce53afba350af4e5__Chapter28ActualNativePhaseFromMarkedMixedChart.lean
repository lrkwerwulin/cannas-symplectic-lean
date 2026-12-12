import CannasHarness.Chapter28ActualNativeMixedSeamConjugate
import CannasHarness.Chapter28ActualOriginalPhaseFromMixedNativeGerm
import CannasHarness.Chapter28ActualCompactMomentSaturation
import CannasHarness.Chapter28ActualUniformMixedOrbitWindow
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativePhaseFromMarkedMixedChart
open CannasHarness.Chapter28ActualNativeMixedSeamConjugate
open CannasHarness.Chapter28ActualOriginalPhaseFromMixedNativeGerm
open CannasHarness.Chapter28ActualRelativeMixedIntegerMarking
open CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization
open CannasHarness.Chapter28ActualCompactMomentSaturation
open CannasHarness.Chapter28ActualUniformMixedOrbitWindow
open CannasHarness.Chapter28ActualNativePatchWindow
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J K E M : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [MulAction (K→Circle) M]

local notation "G₀" => StockMixedGroup I J
local notation "S₀" => StockMixedCell I J
local notation "P₀" => ComplexRadiusProduct I (J→ℝ)
local notation "D₀" => RadiusProduct I (J→ℝ)
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴹ" => (𝓘(ℝ,CircleProductModel J).prod 𝓘(ℝ,P₀))
local notation "Iᴺ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace (CircleProductModel J) (J→Circle) :=
  standardCircleProductChartedSpace J

/-- Actual relative phases from a true native mixed chart on the
compact target. The uniform full-angle window, both moment-saturation
shrinks, seam conjugation and closed-box smoothness are derived
internally; no mixed seam, lifted phase or global seam representation
is assumed. -/
theorem exists_actualNativeRelativePhase_of_markedMixedChart
    {W : Opens S₀} {Y : Opens M} (e : Diffeomorph Iᴹ Iᴺ W Y ∞)
    (ν : M→V) (hν : Continuous ν) (f : M→M) (S O : Set V) (q : V)
    (hS : S⊆range ν) (hO : IsOpen O) (hq : q∈O)
    (hFibre : ν ⁻¹' ({q}:Set V)⊆Y)
    (hf : ContMDiffOn Iᴺ Iᴺ ∞ f (ν ⁻¹' O))
    (hMom : ∀y,ν y∈O→ν (f y)=ν y)
    (hInv : ∀ a : T,∀y,ν (a•y)=ν y)
    (hEq : ∀a : T,∀y,ν y∈O→f (a•y)=a•f y)
    (B : J⊕I→K→ℤ)
    (hRotate : ∀(a : G₀)(p : W),stockMixedAct a p.val∈W)
    (hMark : ∀(a : G₀)(p : W),
      (e ⟨stockMixedAct a p.val,hRotate a p⟩:M)=actualMixedIntegerMarking B a•(e p:M))
    (A : V→L[ℝ]D₀) (hA : Injective A) (c : D₀) (p₀ : J→ℝ)
    (hc : A q+c=(p₀,0))
    (hCenter : ∀t : J→Circle,(t,p₀,(0:I→ℂ))∈W)
    (hCoord : ∀p : W,finiteComplexSquaredRadius p.val.2=A (ν (e p))+c) :
    Nonempty (ActualRelativeLocalPhase ν f S O q) := by
  classical
  obtain ⟨O₁,hO₁,hq₁,hY₁⟩ :=
    exists_actualMomentSaturatedOpenNeighborhood ν hν Y Y.isOpen q hFibre
  let O₀ := O₁∩O
  have hO₀ : IsOpen O₀ := hO₁.inter hO
  have hq₀ : q∈O₀ := ⟨hq₁,hq⟩
  have hY : ν ⁻¹' O₀⊆Y := fun _ hy↦hY₁ hy.1
  let U₀ := actualNativeMixedSeamChartWindow e ν hν O₀ hO₀
  let j₀ : U₀→W := Opens.inclusion (actualPatchWindow_le e ⟨ν ⁻¹' O₀,hO₀.preimage hν⟩)
  have hCent (t : J→Circle) : (t,p₀,(0:I→ℂ))∈U₀ := by
    let x : W := ⟨(t,p₀,0),hCenter t⟩
    have hx : A (ν (e x))+c=(p₀,0) := by
      rw [←hCoord x]
      apply Prod.ext
      · rfl
      · funext i
        simp [finiteComplexSquaredRadius,x]
    have hEqν : ν (e x)=q := hA (add_right_cancel (hx.trans hc.symm))
    apply (actualPatchWindow_mem_iff e ⟨ν ⁻¹' O₀,hO₀.preimage hν⟩ x).mpr
    change ν (e x)∈O₀
    rwa [hEqν]
  obtain ⟨U,hU,hp₀,r,hr,hBox⟩ := exists_actualUniformMixedOrbitWindow (I:=I) (J:=J)
    U₀ U₀.isOpen p₀ hCent
  obtain ⟨F,hF,hFU,hFμ,hFAct,hFread⟩ :=
    exists_actualNativeMixedSeamConjugate e ν hν O₀ hO₀ hY f
      (hf.mono (fun _ hy↦hy.2)) (fun y hy↦hMom y hy.2) hInv
      (fun a y hy↦hEq a y hy.2) (actualMixedIntegerMarking B) hRotate hMark A c hCoord
  let BX : Opens S₀ := ⟨actualMixedSeamWindow (I:=I) U r,
    isOpen_univ.prod (hU.prod (isOpen_set_pi finite_univ (fun i _↦
      isOpen_lt continuous_norm continuous_const)))⟩
  let YX := actualPatchWindow e.symm BX
  have hYX : ν ⁻¹' ({q}:Set V)⊆YX := by
    intro y hy
    let yy : Y := ⟨y,hFibre hy⟩
    let p : W := e.symm yy
    have hN : ν (e p)=q := by
      change ν (e (e.symm yy))=q
      rw [e.apply_symm_apply]
      exact mem_singleton_iff.mp hy
    have hq' := (hCoord p).trans (by rw [hN,hc])
    have hfV : p.val.2.1=p₀ := congrArg Prod.fst hq'
    have hZ (i : I) : ‖p.val.2.2 i‖^2=0 :=
      congrArg (fun z : D₀↦z.2 i) hq'
    apply (actualPatchWindow_mem_iff e.symm BX yy).mpr
    refine ⟨mem_univ _,hfV.symm ▸ hp₀,?_⟩
    intro i _
    change ‖p.val.2.2 i‖<r
    rw [sq_eq_zero_iff.mp (hZ i)]
    exact hr
  obtain ⟨O₂,hO₂,hq₂,hYX₂⟩ :=
    exists_actualMomentSaturatedOpenNeighborhood ν hν YX YX.isOpen q hYX
  let O₃ := O₂∩O₀
  have hO₃ : IsOpen O₃ := hO₂.inter hO₀
  have hq₃ : q∈O₃ := ⟨hq₂,hq₀⟩
  have hP (y : M) (hy : ν y∈O₃) :
      ∃p : W,p.val∈BX ∧ (e p:M)=y := by
    have hYx : y∈YX := hYX₂ hy.1
    let z : Y := ⟨y,actualPatchWindow_le e.symm BX hYx⟩
    exact ⟨e.symm z,(actualPatchWindow_mem_iff e.symm BX z).mp hYx,
      congrArg Subtype.val (e.apply_symm_apply z)⟩
  have hRange : MapsTo (fun x↦A x+c) (S∩O₃) (finiteHalfSquaredRadiusBox U r) := by
    intro x hx
    obtain ⟨y,rfl⟩ := hS hx.1
    obtain ⟨p,hp,hYeq⟩ := hP y hx.2
    change A (ν y)+c∈finiteHalfSquaredRadiusBox U r
    rw [←hYeq,←hCoord p]
    exact finiteComplexSquaredRadius_mem U r hr p.val.2 hp.2
  let q₀ : W := ⟨(1,p₀,0),hCenter 1⟩
  let j : S₀→M := fun p↦ if hp : p∈W then (e ⟨p,hp⟩:M) else e q₀
  have hj (p : W) : j p.val=(e p:M) := dif_pos p.property
  have hBox' : (BX:Set S₀)⊆U₀ := hBox
  exact exists_actualOriginalRelativeLocalPhase_of_mixedNativeGerm ν f S O O₃ q hO₃ hq₃
    (fun _ hx↦hx.2.2) U hU r hr A c hRange B j F (hF.mono hBox')
    (fun p hp↦hFμ ⟨p,hBox' hp⟩) (fun p hp a↦hFAct ⟨p,hBox' hp⟩ a)
    (by
      intro p hp a
      let w : W := j₀ ⟨p,hBox' hp⟩
      exact (hj ⟨stockMixedAct a p,hRotate a w⟩).trans ((hMark a w).trans
        (congrArg (fun y : M↦actualMixedIntegerMarking B a•y) (hj w).symm)))
    (by
      intro y hy
      obtain ⟨p,hp,he⟩ := hP y hy
      let z : U₀ := ⟨p.val,hBox' hp⟩
      let z' : W := j₀ ⟨F p.val,hFU z⟩
      refine ⟨p.val,hp,(hj p).trans he,?_,?_⟩
      · rw [←he]
        exact (hj z').trans (hFread z z'.property)
      · exact (hCoord p).trans (congrArg (fun w : M↦A (ν w)+c) he))

end CannasHarness.Chapter28ActualNativePhaseFromMarkedMixedChart
