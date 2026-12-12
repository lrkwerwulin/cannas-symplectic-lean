import CannasHarness.Chapter28ActualRawStockPhaseJacobian
import CannasHarness.Chapter28ActualOrbitTensorFromCenter
import CannasHarness.CodexAIGCMomentMaps

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open LinearMap (BilinForm)
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalRawCenterOrientations
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualRawSliceAxisWeights
open CannasHarness.Chapter28ActualRawStockPhaseJacobian
open CannasHarness.Chapter28ActualOrbitTensorFromCenter

variable {N I J Y E M:Type} [Fintype N] [Fintype I] [Fintype J] [DecidableEq I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "W" => (I→ℂ)
local notation "F" => (Y×W)
local notation "V" => (D×F)
local notation "Z" => ((D×Y)×W)
local notation "X" => (L×F)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "U" => (ContinuousLinearEquiv.prodAssoc ℝ D Y W)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace V X := prodChartedSpace D L F F

/-- Read the same actual native pullback tensor with its product
factors regrouped so one complex coordinate can be selected. -/
def actualOriginalRawCenterBilinear
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (wForm:Form E M 2) (x:X) : BilinForm ℝ Z := by
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) x
  let a : Z [⋀^Fin 2]→L[ℝ] ℝ := (wForm (e x)).compContinuousLinearMap (d.comp (U).toContinuousLinearMap)
  let z := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=Z) («F»:=ℝ) (0:Fin 1)).symm
  let l : (Z→L[ℝ]ℝ)→ₗ[ℝ](Z→ₗ[ℝ]ℝ) :=
    { toFun := fun f↦f.toLinearMap
      map_add' := fun _ _↦rfl
      map_smul' := fun _ _↦rfl }
  exact l.comp (z.toLinearEquiv.toLinearMap.comp a.curryLeft.toLinearMap)

omit [Fintype N] [DecidableEq I] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualOriginalRawCenterBilinear_eval
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (wForm:Form E M 2) (x:X) (u v:Z) :
    actualOriginalRawCenterBilinear e wForm x u v=actualChartTensor e wForm x (U u) (U v) := by
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) x
  let a : Z [⋀^Fin 2]→L[ℝ] ℝ := (wForm (e x)).compContinuousLinearMap (d.comp (U).toContinuousLinearMap)
  change (a.curryLeft u) (fun _ : Fin 1↦v)=wForm (e x) ![d (U u),d (U v)]
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  change wForm (e x) _ = wForm (e x) ![d (U u),d (U v)]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [Fintype N] [DecidableEq I] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualOriginalRawCenterBilinear_alt
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (wForm:Form E M 2) (x:X) :
    (actualOriginalRawCenterBilinear e wForm x).IsAlt := by
  intro u
  rw [actualOriginalRawCenterBilinear_eval]
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) x
  change wForm (e x) ![d (U u),d (U u)]=0
  exact (wForm (e x)).map_eq_zero_of_eq ![d (U u),d (U u)] (i:=0) (j:=1) rfl (by decide)

omit [Fintype N] [DecidableEq I] in
theorem actualOriginalRawCenterBilinear_nondegenerate
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (η:SymplecticForm E M) (x:X) (hx:x∈e.source) :
    (actualOriginalRawCenterBilinear e η.form x).Nondegenerate := by
  let dd₁ := (PartialDiffeomorph.isLocalDiffeomorphAt Iₓ Iₘ ∞ e hx).mfderivToContinuousLinearEquiv (by simp : (∞:ℕ∞ω)≠0)
  let dd : Z≃L[ℝ]E := (U).trans dd₁
  let b := actualOriginalRawCenterBilinear e η.form x
  have hLeft (u:Z) (hu:∀v:Z,b u v=0) : u=0 := by
    apply dd.injective
    rw [map_zero]
    apply η.isSymplectic.2.2 (e x) (dd u)
    intro v
    obtain ⟨w,hw⟩:=dd.surjective v
    rw [←hw]
    exact (actualOriginalRawCenterBilinear_eval e η.form x u w).symm.trans (hu w)
  refine ⟨hLeft,fun u hu↦hLeft u (fun v↦?_ )⟩
  have h := (actualOriginalRawCenterBilinear_alt e η.form x).neg_eq u v
  change -b u v=b v u at h
  rw [hu v] at h
  exact neg_eq_zero.mp h

/-- Starting with a real original equivariant native orbit chart
in stock rotation coordinates, derive the actual native half-turn
symmetry of its center tensor from original action symplecticity.
Consequently all marked complex axes have nonzero area and their
positive orientations are computed without any tensor or sign input. -/
theorem actualOriginalRawCenter_sliceWeights_and_orientation
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (hη:ψ.IsSymplectic η)
    (α:(I→Circle)→*G) (e:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (t:L) (y:Y) (hCenter:(t,y,(0:W))∈e.source)
    (hAct:∀c:I→Circle,∀x∈e.source,
      e (x.1,actualStockTransverseRotation Y c x.2)=ψ.action (α c) (e x)) :
    let x : X := (t,y,0)
    let b := actualOriginalRawCenterBilinear e η.form x
    (∀i:I,∀w:Z,w.2 i=0→∀z:ℂ,b (actualRawCenterAxis i z) w=0) ∧
    (∀i:I,b (actualRawCenterAxis i 1) (actualRawCenterAxis i Complex.I)≠0) ∧
    ∃ s:I→Bool,∀i:I,0<b (actualRawCenterAxis i 1)
      (actualRawCenterAxis i (if s i then -Complex.I else Complex.I)) := by
  let x : X := (t,y,0)
  let b := actualOriginalRawCenterBilinear e η.form x
  have hInv (i:I) (u v:Z) : b (actualRawCenterSingleFlip i u) (actualRawCenterSingleFlip i v)=b u v := by
    let c := actualRawStockHalfTurn i
    let σ := actualRawStockPhaseDiffeomorph (Y:=Y) (J:=J) c
    let a : M→M := ψ.action (α c)
    have hs : ContMDiff Iₘ Iₘ ∞ a := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have hEq (q:X) (hq:q∈e.source) : e (σ q)=a (e q) := hAct c q hq
    have hSq : σ x=x := by
      change (t,actualStockTransverseRotation Y c (y,0))=(t,y,0)
      refine Prod.ext rfl (Prod.ext rfl (funext fun k↦?_ ))
      change (c k:ℂ)*0=0
      rw [mul_zero]
    have hω (p:M) (u v:E) :
        let A : E→L[ℝ]E := mfderiv Iₘ Iₘ a p
        Form.eval₂ η.form (a p) (A u) (A v)=Form.eval₂ η.form p u v := by
      let A : E→L[ℝ]E := mfderiv Iₘ Iₘ a p
      have h := congrArg (fun wForm:Form E M 2↦Form.eval₂ wForm p u v) (hη (α c))
      have he : Form.eval₂ (Form.pullback a η.form) p u v = Form.eval₂ η.form (a p) (A u) (A v) := by
        change η.form (a p) (fun i↦A (![u,v] i))=η.form (a p) ![A u,A v]
        congr 1
        funext i
        fin_cases i <;> rfl
      exact he.symm.trans h
    have hJet (w:Z) :
        (mfderiv Iₓ Iₓ (σ:X→X) x:V→L[ℝ]V) (U w)=U (actualRawCenterSingleFlip i w) := by
      have hJ := actualRawStockPhaseDiffeomorph_native_jet c x (U w)
      exact hJ.trans (congrArg (fun q:F↦(w.1.1,q))
        (actualRawStockHalfTurn_rotates (Y:=Y) i (w.1.2,w.2)))
    have hh := actualChartTensor_transport e η.form σ a hs hEq hω x hCenter
      (hSq.symm ▸ hCenter) (U u) (U v)
    change actualChartTensor e η.form (σ x)
      ((mfderiv Iₓ Iₓ (σ:X→X) x:V→L[ℝ]V) (U u))
      ((mfderiv Iₓ Iₓ (σ:X→X) x:V→L[ℝ]V) (U v))=
      actualChartTensor e η.form x (U u) (U v) at hh
    rw [hJet u,hJet v,hSq] at hh
    simp only [b,actualOriginalRawCenterBilinear_eval]
    exact hh
  have hAlt := actualOriginalRawCenterBilinear_alt e η.form x
  have hND := actualOriginalRawCenterBilinear_nondegenerate e η x hCenter
  exact ⟨fun i w hw z↦actualRawCenterAxis_orthogonal b hInv i z w hw,
    actualRawCenterAxis_area_ne_zero b hAlt hND hInv,actualRawCenterAxis_positive_orientation b hAlt hND hInv⟩

#print axioms actualOriginalRawCenterBilinear_nondegenerate
#print axioms actualOriginalRawCenter_sliceWeights_and_orientation
end CannasHarness.Chapter28ActualOriginalRawCenterOrientations
