import CannasHarness.CannasSix.Ch18.ActualElapsedPicardGerm
import CannasHarness.CannasSix.Ch18.LieFieldGeometry
import CannasHarness.CodexAIGCChapter10ContactMoserSmoothCutoff
import CannasHarness.CodexAIGCChapter06CompactFlowUniformization
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import CannasHarness.CannasSix.Ch18.ChartCommutingLieBracket
import CannasHarness.CannasSix.Ch18.SignedPicardFieldPreservation

/-! Strengthen the actual local time map to a jointly smooth genuine
germ whose fixed-time maps preserve the other, commuting native
vector field. The extra input is a native Lie bracket identity; its
consequence uses the actual initial-point derivative of the signed
Picard path, not a postulated variational matrix. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000

noncomputable section
open Set Function Filter Metric Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch18LocalPreservingGerm

open Ch18TimeParameterizedPicard Ch18ActualElapsedPicard
open Ch10ContactMoserSmoothCutoff Ch10ContactMoserIntervalPathIntegral
open Ch06CompactFlowUniformization Ch18ChartBracket Ch18SignedPicardPreservation

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IPE" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))

omit [FiniteDimensional ℝ E] in
private theorem inverse_pushes_chart_field
    (X : SmoothVectorField E M) (p : M) (a : E)
    (ha : a ∈ (chartAt E p).target) :
    let e := chartAt E p
    (show E from mfderiv IE IE e.symm a
      (mfderiv IE IE e (e.symm a) (X.atPoint (e.symm a)))) =
      (show E from X.atPoint (e.symm a)) := by
  let e := chartAt E p
  let b := e.symm a
  have h := (mdifferentiable_chart (I := IE) p).symm_comp_deriv (e.map_target ha)
  have he : e b = a := e.right_inv ha
  have hd : (show E →L[ℝ] E from mfderiv IE IE e.symm (e b)) =
      (show E →L[ℝ] E from mfderiv IE IE e.symm a) :=
    congrArg (fun x : E => (show E →L[ℝ] E from mfderiv IE IE e.symm x)) he
  change (show E →L[ℝ] E from mfderiv IE IE e.symm (e b)).comp
    (show E →L[ℝ] E from mfderiv IE IE e b) = ContinuousLinearMap.id ℝ E at h
  rw [hd] at h
  exact congrArg (fun A : E →L[ℝ] E => A (X.atPoint b)) h

/-- A true local flow germ, chosen from the actual signed-time
chart construction, preserves the second vector field on its entire
open signed time rectangle when the native bracket vanishes. -/
theorem exists_localFlowGerm_preserving (X Bfield : SmoothVectorField E M) (p : M)
    (hZero : ∀ x : M, VectorField.mlieBracket IE X.atPoint Bfield.atPoint x = 0) :
    ∃ L : LocalFlowGerm X.atPoint p, ∀ t ∈ Ioo (-L.radius) L.radius,
      ∀ x ∈ L.neighborhood,
        mfderiv IE IE (fun q : M => L.timeMap (t,q)) x (Bfield.atPoint x) =
          Bfield.atPoint (L.timeMap (t,x)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := chartAt E p
  let a := e p
  have hp : p ∈ e.source := mem_chart_source E p
  have ha : a ∈ e.target := e.map_source hp
  let Y : E → E := fun u => mfderiv IE IE e (e.symm u) (X.atPoint (e.symm u))
  have hY : ContDiffOn ℝ ∞ Y e.target := Ch18LieInclusions.smoothVectorField_coordInChart X p
  let V : ℝ × E → E := fun z => Y z.2
  have hV : ContDiffOn ℝ ∞ V (Ioo (-2 : ℝ) 3 ×ˢ e.target) :=
    hY.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  obtain ⟨U,hU,hUa,hUt,K,hK,hKV⟩ :=
    exists_globalSmooth_eqOn_unitTime_tube e.open_target ha V hV
  let Z : E → E := fun u => K (0,u)
  have hZ : ContDiff ℝ ∞ Z := hK.comp (contDiff_const.prodMk contDiff_id)
  have hZY : EqOn Z Y U := fun u hu =>
    hKV (show ((0 : ℝ),u) ∈ UnitInterval ×ˢ U from ⟨zeroUnitTime.property,hu⟩)
  obtain ⟨r,hr,w,hws,hw,hPaths,hTime⟩ := exists_actualElapsedPicardGerm Z hZ a U hU hUa
  let D : Set M := e.source ∩ e ⁻¹' ball a r
  have hD : IsOpen D := e.isOpen_inter_preimage isOpen_ball
  have hDp : p ∈ D := ⟨hp,mem_ball_self hr⟩
  let T : Set (ℝ × E) := Ioo (-r) r ×ˢ ball a r
  let W : ℝ × E → E := fun z => w z oneUnitTime
  have hWU (z : ℝ × E) (hz : z ∈ T) : W z ∈ U := by
    have hh := (hPaths z hz).2 (1 : ℝ) oneUnitTime.property
    have he : extendPath (w z) (1 : ℝ) = w z oneUnitTime :=
      extendPath_of_mem (w z) oneUnitTime.property
    change w z oneUnitTime ∈ U
    rw [← he]
    exact hh
  let G : ℝ × M → M := fun z => e.symm (W (z.1,e z.2))
  refine ⟨⟨r,hr,D,hD,hDp,G,?_,?_,?_⟩,?_⟩
  · rintro ⟨t,x⟩ htx
    have hx : x ∈ D := htx.2
    let j : ℝ × M → ℝ × E := fun z => (z.1,e z.2)
    have hJz : j (t,x) ∈ T := ⟨htx.1,hx.2⟩
    have hE : ContMDiffAt IE IE ∞ e x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IE) p) hx.1
    have hSnd : ContMDiffAt IPE IE ∞ (Prod.snd : ℝ × M → M) (t,x) :=
      contMDiffAt_snd
    have hSecond : ContMDiffAt IPE IE ∞ (fun z : ℝ × M => e z.2) (t,x) :=
      hE.comp (t,x) hSnd
    have hJ : ContMDiffAt IPE IPE ∞ j (t,x) :=
      contMDiffAt_fst.prodMk hSecond
    have hW : ContMDiffAt IPE IE ∞ W (j (t,x)) := by
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (hw.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hJz)).contMDiffAt
    have hI : ContMDiffAt IE IE ∞ e.symm (W (j (t,x))) :=
      contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := IE) p) (hUt (hWU (j (t,x)) hJz))
    exact (hI.comp (t,x) (hW.comp (t,x) hJ)).contMDiffWithinAt
  · intro x hx
    change e.symm (W (0,e x)) = x
    rw [show W (0,e x) = e x from (hTime (e x) hx.2).1]
    exact e.left_inv hx.1
  · intro x hx t ht
    let g : ℝ → E := fun u => W (u,e x)
    let q := g t
    have hq : q ∈ U := hWU (t,e x) ⟨ht,hx.2⟩
    let A : E →L[ℝ] E := mfderiv IE IE e.symm q
    have hA : HasMFDerivAt IE IE (e.symm : E → M) (g t) A :=
      ((mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm (hUt hq)).hasMFDerivAt
    have hDer : HasDerivAt g (Z q) t := (hTime (e x) hx.2).2 t ht
    have hDerM : HasMFDerivAt IR IE g t ((1 : ℝ →L[ℝ] ℝ).smulRight (Z q)) :=
      hDer.hasFDerivAt.hasMFDerivAt
    have h := hA.comp t hDerM
    have hqX : A (Z q) = (show E from X.atPoint (e.symm q)) := by
      rw [hZY hq]
      exact inverse_pushes_chart_field X p q (hUt hq)
    have hLin : A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (Z q)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (show E from X.atPoint (e.symm q)) := by
      apply ContinuousLinearMap.ext
      intro s
      change A (s • Z q) = s • (show E from X.atPoint (e.symm q))
      exact (A.map_smul s (Z q)).trans (congrArg (fun v : E => s • v) hqX)
    have hNative := (congrArg (fun L : ℝ →L[ℝ] E =>
      HasMFDerivAt IR IE (fun u => G (u,x)) t L) hLin).mp h
    exact hNative.hasMFDerivWithinAt

  · intro t ht x hx
    let k := e x
    let P₀ : Set E := ball a r
    let wₜ : E → Ch10ContactMoserSmoothPicardOperator.Path E := fun y => w (t,y)
    let B : E → E := coordinateField Bfield.atPoint p
    have hk : k ∈ P₀ := hx.2
    have hB : ContDiffOn ℝ ∞ B e.target :=
      Ch18LieInclusions.smoothVectorField_coordInChart Bfield p
    have hInput : ContDiffOn ℝ ∞ (fun y : E => (t,y)) P₀ :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    have hPathC : ContDiffOn ℝ ∞ wₜ P₀ :=
      hws.comp hInput (fun _ hy => ⟨ht,hy⟩)
    have hPathD : DifferentiableOn ℝ wₜ P₀ := hPathC.differentiableOn (by simp)
    have hPathF (y : E) (hy : y ∈ P₀) :
        signedPicard Z hZ.continuous ((t,y),wₜ y) = wₜ y :=
      (hPaths (t,y) ⟨ht,hy⟩).1
    have hAll (s : ℝ) (hs : s ∈ UnitInterval) : extendPath (wₜ k) s ∈ U :=
      (hPaths (t,k) ⟨ht,hk⟩).2 s hs
    have hBD (s : ℝ) (hs : s ∈ UnitInterval) :
        DifferentiableAt ℝ B (extendPath (wₜ k) s) :=
      (hB.contDiffAt (e.open_target.mem_nhds (hUt (hAll s hs)))).differentiableAt (by simp)
    have hBr (s : ℝ) (hs : s ∈ UnitInterval) :
        fderiv ℝ B (extendPath (wₜ k) s) (Z (extendPath (wₜ k) s)) =
          fderiv ℝ Z (extendPath (wₜ k) s) (B (extendPath (wₜ k) s)) := by
      let q := extendPath (wₜ k) s
      have hq : q ∈ U := hAll s hs
      have he : Z =ᶠ[𝓝 q] Y := by
        filter_upwards [hU.mem_nhds hq] with a ha
        exact hZY ha
      change fderiv ℝ B q (Z q) = fderiv ℝ Z q (B q)
      rw [hZY hq,he.fderiv_eq]
      exact coordinateField_commute_of_mlieBracket_eq_zero X Bfield p q (hUt hq) (hZero (e.symm q))
    have hVar := signedPicard_carries_commutingVector Z hZ B t isOpen_ball wₜ hPathD hPathF k hk hBD hBr
    let z := W (t,k)
    let A : E →L[ℝ] E := mfderiv IE IE e x
    let J : E →L[ℝ] E := fderiv ℝ (fun y : E => W (t,y)) k
    let C : E →L[ℝ] E := mfderiv IE IE e.symm z
    have hz : z ∈ e.target := hUt (hWU (t,k) ⟨ht,hk⟩)
    have hA : HasMFDerivAt IE IE (e : M → E) x A :=
      ((mdifferentiable_chart (I := IE) p).mdifferentiableAt hx.1).hasMFDerivAt
    have hWₜ : ContDiffOn ℝ ∞ (fun y : E => W (t,y)) P₀ :=
      hw.comp hInput (fun _ hy => ⟨ht,hy⟩)
    have hJ : HasMFDerivAt IE IE (fun y : E => W (t,y)) k J :=
      (((hWₜ.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hk)).hasFDerivAt).hasMFDerivAt
    have hC : HasMFDerivAt IE IE (e.symm : E → M) z C :=
      ((mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm hz).hasMFDerivAt
    have hGd : HasMFDerivAt IE IE (fun y : M => G (t,y)) x (C.comp (J.comp A)) :=
      hC.comp x (hJ.comp x hA)
    have hDA : A (Bfield.atPoint x) = B k := by
      change (show E from mfderiv IE IE e x (Bfield.atPoint x)) =
        (show E from mfderiv IE IE e (e.symm (e x)) (Bfield.atPoint (e.symm (e x))))
      exact (congrArg
        (fun y : M => (show E from mfderiv IE IE e y (Bfield.atPoint y)))
        (e.left_inv hx.1)).symm
    have hDJ : J (B k) = B z := hVar
    have hDC : C (B z) = (show E from Bfield.atPoint (e.symm z)) :=
      inverse_pushes_chart_field Bfield p z hz
    change (show E from mfderiv IE IE (fun y : M => G (t,y)) x (Bfield.atPoint x)) =
      (show E from Bfield.atPoint (e.symm z))
    exact (congrArg (fun D : E →L[ℝ] E => D (Bfield.atPoint x)) hGd.mfderiv).trans
      ((congrArg C ((congrArg J hDA).trans hDJ)).trans hDC)

end CannasHarness.Smooth.Ch18LocalPreservingGerm
