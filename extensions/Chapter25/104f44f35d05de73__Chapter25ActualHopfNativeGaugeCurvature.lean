import CannasHarness.Chapter25ActualHopfNativeGaugeConnection
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Literal curvature invariance of the original round Hopf connection.
Use the accepted original inverse gauge law and local radian arguments,
so the only extra derivative is a symmetric real Hessian. No global
argument, integral, or curvature space of arbitrary connections is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4900000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeGaugeCurvature
open Set Function Filter Complex ComplexConjugate
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeTotalCurvature
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart (bookRoundSphereDenominator
  bookRoundSphereDenominator_pos)

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR
local notation "D" => bookRoundSphereDenominator

abbrev actualHopfGaugeClockPoint (i : Fin 2) (a : ℝ) (p : ℂ × ℝ) : HopfS3 :=
  ((actualHopfCapClockChart i a).symm p).val

private theorem clockPoint_eq_capParam (i : Fin 2) (a : ℝ) :
    actualHopfGaugeClockPoint i a = actualHopfCapParam i := by
  funext p
  change ((actualHopfCapClockChart i a).symm p).val = actualHopfCapParam i p
  rw [actualHopfCapClockChart_inverse]
  rfl

private theorem clockPoint_contMDiff (i : Fin 2) (a : ℝ) :
    ContMDiff IBR IT ∞ (actualHopfGaugeClockPoint i a) := by
  rw [clockPoint_eq_capParam]
  exact actualHopfCapParam_contMDiff i

private theorem baseParam_contMDiff (i : Fin 2) :
    ContMDiff IB IB ∞ (actualHopfBaseCapParam i) :=
  (contMDiff_subtype_val (U := hopfCapOpen i)).comp (actualCapStereoInverse_contMDiff i)

private theorem clockPoint_projects (i : Fin 2) (a : ℝ) :
    actualHopfRound ∘ actualHopfGaugeClockPoint i a =
      actualHopfBaseCapParam i ∘ (Prod.fst : ℂ × ℝ → ℂ) := by
  rw [clockPoint_eq_capParam]
  exact funext (actualHopfCapParam_projects i)

private theorem clockPoint_projected_derivative (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    mfderiv IT IB actualHopfRound (actualHopfGaugeClockPoint i a p)
      (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p s) =
    mfderiv IB IB (actualHopfBaseCapParam i) p.1 s.1 := by
  let Z := actualHopfGaugeClockPoint i a
  let B := actualHopfBaseCapParam i
  have hZ : MDifferentiableAt IBR IT Z p := (clockPoint_contMDiff i a).mdifferentiableAt (by simp)
  have hP : MDifferentiableAt IT IB actualHopfRound (Z p) :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have hB : MDifferentiableAt IB IB B p.1 := (baseParam_contMDiff i).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp_apply (f := Z) (g := actualHopfRound) p hP hZ s
  have hF : MDifferentiableAt IBR IB (Prod.fst : ℂ × ℝ → ℂ) p := mdifferentiableAt_fst
  have h₂ := mfderiv_comp_apply (f := (Prod.fst : ℂ × ℝ → ℂ)) (g := B) p hB hF s
  rw [mfderiv_fst] at h₂
  change mfderiv IBR IB (B ∘ Prod.fst) p s = mfderiv IB IB B p.1 s.1 at h₂
  have he : actualHopfRound ∘ Z = B ∘ Prod.fst := clockPoint_projects i a
  rw [he] at h₁
  exact h₁.symm.trans h₂

private def angularWindow (c : ℝ) : OpenPartialHomeomorph ℝ RadianGroup :=
  actualCircleWindow (2 * Real.pi) Real.two_pi_pos c

private theorem angularWindow_maximalAtlas (c : ℝ) :
    (angularWindow c).symm ∈ IsManifold.maximalAtlas IR ∞ RadianGroup :=
  IsManifold.subset_maximalAtlas (actualAddCircleWindow_mem_atlas (2 * Real.pi) Real.two_pi_pos c)

/-- The actual local argument read in the original stereographic
coordinates. It is only asserted smooth where the original circle
value lies in the target of the indicated true angular window. -/
def actualHopfGaugeStereoArgument (f : HopfS2 → RadianGroup) (i : Fin 2) (c : ℝ) (w : ℂ) : ℝ :=
  (angularWindow c).symm (f (actualHopfBaseCapParam i w))

theorem actualHopfGaugeStereoArgument_contDiffAt (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (i : Fin 2) (c : ℝ) (w : ℂ)
    (hw : f (actualHopfBaseCapParam i w) ∈
      (actualCircleWindow (2 * Real.pi) Real.two_pi_pos c).target) :
    ContDiffAt ℝ ∞ (actualHopfGaugeStereoArgument f i c) w := by
  have hs : ContMDiffAt IR IR ∞ (angularWindow c).symm (f (actualHopfBaseCapParam i w)) :=
    contMDiffAt_of_mem_maximalAtlas (angularWindow_maximalAtlas c) hw
  have hA : ContMDiffAt IB IR ∞ (actualHopfGaugeStereoArgument f i c) w :=
    hs.comp w (hf.comp (baseParam_contMDiff i)).contMDiffAt
  exact hA.contDiffAt

/-- The inverse gauge transform of exactly the original α, evaluated
on constant coordinate vectors in the same actual total clock chart. -/
def actualHopfGaugeClockCoeff (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f)
    (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) : ℝ :=
  actualHopfGaugePullbackAlpha (actualHopfGaugeDiffeomorph f hf).symm
    (actualHopfGaugeClockPoint i a p) (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p s)

theorem actualHopfGaugeClockCoeff_on_window (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (i : Fin 2) (a c : ℝ) (p s : ℂ × ℝ)
    (hp : f (actualHopfBaseCapParam i p.1) ∈
      (actualCircleWindow (2 * Real.pi) Real.two_pi_pos c).target) :
    actualHopfGaugeClockCoeff f hf i a p s =
      actualHopfClockConnectionCoeff i a p s -
        fderiv ℝ (actualHopfGaugeStereoArgument f i c) p.1 s.1 := by
  let Z := actualHopfGaugeClockPoint i a
  let B := actualHopfBaseCapParam i
  let θ : HopfS2 → ℝ := (angularWindow c).symm ∘ f
  have hz : actualHopfRound (Z p) = B p.1 := congrFun (clockPoint_projects i a) p
  have hA := congrArg (fun L : TangentSpace IT (Z p) →L[ℝ] ℝ =>
      L (mfderiv IBR IT Z p s)) (actualHopfGaugeAlpha_inverse_pullback f hf (Z p))
  change actualHopfGaugeClockCoeff f hf i a p s =
    actualHopfClockConnectionCoeff i a p s -
      actualHopfGaugeBaseAngular f (actualHopfRound (Z p))
        (mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p s)) at hA
  have hV : mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p s) =
      mfderiv IB IB B p.1 s.1 := clockPoint_projected_derivative i a p s
  let v : ℂ := mfderiv IB IB B p.1 s.1
  have hv : mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p s) = v := hV
  have hCorrection : actualHopfGaugeBaseAngular f (actualHopfRound (Z p))
      (mfderiv IT IB actualHopfRound (Z p) (mfderiv IBR IT Z p s)) =
      actualHopfGaugeBaseAngular f (B p.1) v :=
    (congrArg (fun x : ℂ => actualHopfGaugeBaseAngular f (actualHopfRound (Z p)) x) hv).trans
      (congrArg (fun b : HopfS2 => actualHopfGaugeBaseAngular f b v) hz)
  have hθ : ContMDiffAt IB IR ∞ θ (B p.1) :=
    (contMDiffAt_of_mem_maximalAtlas (angularWindow_maximalAtlas c) hp).comp (B p.1) hf.contMDiffAt
  have hT : MDifferentiableAt IB IR θ (B p.1) := hθ.mdifferentiableAt (by simp)
  have hB : MDifferentiableAt IB IB B p.1 := (baseParam_contMDiff i).mdifferentiableAt (by simp)
  have h₁ : actualHopfGaugeBaseAngular f (B p.1) v = mfderiv IB IR θ (B p.1) v :=
    actualHopfGaugeBaseAngular_on_window f hf (B p.1) c hp v
  have h₂ := mfderiv_comp_apply (f := B) (g := θ) p.1 hT hB s.1
  change mfderiv IB IR (actualHopfGaugeStereoArgument f i c) p.1 s.1 =
    mfderiv IB IR θ (B p.1) v at h₂
  rw [mfderiv_eq_fderiv] at h₂
  exact hA.trans (congrArg (fun x : ℝ => actualHopfClockConnectionCoeff i a p s - x)
    (hCorrection.trans (h₁.trans h₂.symm)))

private theorem clockCoeff_differentiableAt (i : Fin 2) (a : ℝ) (p s : ℂ × ℝ) :
    DifferentiableAt ℝ (fun q => actualHopfClockConnectionCoeff i a q s) p := by
  have he : (fun q => actualHopfClockConnectionCoeff i a q s) =
      fun q : ℂ × ℝ => -(conj q.1*s.1).im / D q.1 + s.2 := by
    funext q
    change actualHopfConnection (actualHopfGaugeClockPoint i a q)
      (mfderiv IBR IT (actualHopfGaugeClockPoint i a) q s) = _
    rw [clockPoint_eq_capParam]
    rcases q with ⟨w,t⟩
    rcases s with ⟨v,b⟩
    exact actualHopfConnection_capParam i w v t b
  rw [he]
  let k : ℂ → ℝ := fun w => -(conj w*s.1).im / D w
  have hD : DifferentiableAt ℝ D p.1 := by
    change DifferentiableAt ℝ (fun w : ℂ => 1 + (w.re*w.re + w.im*w.im)) p.1
    exact (differentiableAt_const _).add
      ((Complex.reCLM.differentiableAt.mul Complex.reCLM.differentiableAt).add
        (Complex.imCLM.differentiableAt.mul Complex.imCLM.differentiableAt))
  have hN : DifferentiableAt ℝ (fun w : ℂ => -(conj w*s.1).im) p.1 :=
    (Complex.imCLM.differentiableAt.comp p.1
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt).mul_const s.1)).neg
  have hI : DifferentiableAt ℝ (fun w : ℂ => (D w)⁻¹) p.1 :=
    hD.inv (bookRoundSphereDenominator_pos p.1).ne'
  have hk : DifferentiableAt ℝ k p.1 := by
    change DifferentiableAt ℝ (fun w : ℂ => -(conj w*s.1).im / D w) p.1
    simp only [div_eq_mul_inv]
    exact hN.mul hI
  have hF : DifferentiableAt ℝ (Prod.fst : ℂ × ℝ → ℂ) p :=
    hasFDerivAt_fst.differentiableAt
  exact (hk.comp p hF).add (differentiableAt_const s.2)

private theorem hessian_slot_fderiv {ψ : ℂ → ℝ} (p s u : ℂ × ℝ)
    (h : DifferentiableAt ℝ (fderiv ℝ ψ) p.1) :
    fderiv ℝ (fun q : ℂ × ℝ => fderiv ℝ ψ q.1 s.1) p u =
      fderiv ℝ (fderiv ℝ ψ) p.1 u.1 s.1 := by
  let E : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ s.1
  have hE : HasFDerivAt (fun x : ℂ => E (fderiv ℝ ψ x))
      (E.comp (fderiv ℝ (fderiv ℝ ψ) p.1)) p.1 :=
    E.hasFDerivAt.comp p.1 h.hasFDerivAt
  have hd := hE.comp p hasFDerivAt_fst
  exact congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L u) hd.fderiv

/-- Native clock coefficient exterior of the actual transformed α. -/
def actualHopfGaugeClockExterior (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f)
    (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) : ℝ :=
  fderiv ℝ (fun q => actualHopfGaugeClockCoeff f hf i a q v) p u -
    fderiv ℝ (fun q => actualHopfGaugeClockCoeff f hf i a q u) p v

/-- Exact cancellation of the local angular correction in the
exterior, by genuine C² Hessian symmetry on the actual cap. -/
theorem actualHopfGaugeClockExterior_eq_original (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    actualHopfGaugeClockExterior f hf i a p u v =
      fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q v) p u -
        fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q u) p v := by
  let B := actualHopfBaseCapParam i
  obtain ⟨c,hc,_⟩ := actualHopfGaugeBaseAngular_exists_window f hf (B p.1)
  let ψ := actualHopfGaugeStereoArgument f i c
  have hψ : ContDiffAt ℝ ∞ ψ p.1 := actualHopfGaugeStereoArgument_contDiffAt f hf i c p.1 hc
  have h2 : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
    change (↑(2 : ℕ∞) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.2 le_top
  have h21 : (1 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := h2
  have hDF : DifferentiableAt ℝ (fderiv ℝ ψ) p.1 :=
    (hψ.fderiv_right (m := 1) h21).differentiableAt one_ne_zero
  have hs : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using h2
  have hsym : IsSymmSndFDerivAt ℝ ψ p.1 := hψ.isSymmSndFDerivAt hs
  have hB : Continuous (fun q : ℂ × ℝ => f (B q.1)) :=
    (hf.continuous.comp (baseParam_contMDiff i).continuous).comp continuous_fst
  have hNear (s : ℂ × ℝ) : (fun q => actualHopfGaugeClockCoeff f hf i a q s) =ᶠ[𝓝 p]
      (fun q : ℂ × ℝ => actualHopfClockConnectionCoeff i a q s - fderiv ℝ ψ q.1 s.1) := by
    filter_upwards [hB.continuousAt ((angularWindow c).open_target.mem_nhds hc)] with q hq
    exact actualHopfGaugeClockCoeff_on_window f hf i a c q s hq
  have hF (s w : ℂ × ℝ) :
      fderiv ℝ (fun q => actualHopfGaugeClockCoeff f hf i a q s) p w =
        fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q s) p w -
          fderiv ℝ (fderiv ℝ ψ) p.1 w.1 s.1 := by
    let E : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ s.1
    have d₂ : DifferentiableAt ℝ (fun q : ℂ × ℝ => fderiv ℝ ψ q.1 s.1) p :=
      ((E.differentiableAt.comp p.1 hDF).comp p hasFDerivAt_fst.differentiableAt)
    have hD : fderiv ℝ (fun q => actualHopfGaugeClockCoeff f hf i a q s) p =
        fderiv ℝ (fun q : ℂ × ℝ => actualHopfClockConnectionCoeff i a q s - fderiv ℝ ψ q.1 s.1) p :=
      (hNear s).fderiv_eq
    have d := fderiv_fun_sub (clockCoeff_differentiableAt i a p s) d₂
    have hd := congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L w) (hD.trans d)
    change fderiv ℝ (fun q => actualHopfGaugeClockCoeff f hf i a q s) p w =
      fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q s) p w -
        fderiv ℝ (fun q : ℂ × ℝ => fderiv ℝ ψ q.1 s.1) p w at hd
    exact hd.trans (congrArg (fun x : ℝ =>
      fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q s) p w - x)
        (hessian_slot_fderiv p s w hDF))
  unfold actualHopfGaugeClockExterior
  rw [hF v u,hF u v,hsym.eq u.1 v.1]
  ring

/-- In every original clock window, the transformed exterior is the
pullback of literally the already constructed original base curvature β. -/
theorem actualHopfGaugeClockExterior_eq_actual_beta (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    actualHopfGaugeClockExterior f hf i a p u v =
      actualHopfGlobalPulledCurvature (actualHopfGaugeClockPoint i a p)
        (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p u)
        (mfderiv IBR IT (actualHopfGaugeClockPoint i a) p v) :=
  (actualHopfGaugeClockExterior_eq_original f hf i a p u v).trans
    (actualHopfGlobalPulledCurvature_in_clock i a p u v)

/-- The same global pullback is also invariant as an actual tensor under
the true base-dependent inverse gauge, not only each fixed phase. -/
theorem actualHopfGaugeInverse_preserves_actual_beta (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (z : HopfS3) (u v : TangentSpace IT z) :
    actualHopfGlobalPulledCurvature ((actualHopfGaugeDiffeomorph f hf).symm z)
      (mfderiv IT IT (actualHopfGaugeDiffeomorph f hf).symm z u)
      (mfderiv IT IT (actualHopfGaugeDiffeomorph f hf).symm z v) =
      actualHopfGlobalPulledCurvature z u v := by
  let G : HopfS3 → HopfS3 := (actualHopfGaugeDiffeomorph f hf).symm
  have hG : MDifferentiableAt IT IT G z :=
    (actualHopfGaugeDiffeomorph f hf).symm.contMDiff.mdifferentiableAt (by simp)
  have hP : MDifferentiableAt IT IB actualHopfRound (G z) :=
    actualHopfRound_contMDiff.mdifferentiableAt (by simp)
  have he : actualHopfRound ∘ G = actualHopfRound :=
    funext (fun p => actualHopfGaugeAct_over_base (fun q => (f q)⁻¹) p)
  have hz : actualHopfRound (G z) = actualHopfRound z := congrFun he z
  have hD (x : TangentSpace IT z) :
      mfderiv IT IB actualHopfRound (G z) (mfderiv IT IT G z x) =
        mfderiv IT IB actualHopfRound z x := by
    have h := mfderiv_comp_apply (f := G) (g := actualHopfRound) z hP hG x
    rw [he] at h
    exact h.symm
  let U : ℂ := mfderiv IT IB actualHopfRound z u
  let V : ℂ := mfderiv IT IB actualHopfRound z v
  have hu : mfderiv IT IB actualHopfRound (G z) (mfderiv IT IT G z u) = U := hD u
  have hv : mfderiv IT IB actualHopfRound (G z) (mfderiv IT IT G z v) = V := hD v
  change actualHopfBaseCurvature (actualHopfRound (G z))
    (mfderiv IT IB actualHopfRound (G z) (mfderiv IT IT G z u))
    (mfderiv IT IB actualHopfRound (G z) (mfderiv IT IT G z v)) =
      actualHopfBaseCurvature (actualHopfRound z) U V
  calc
    _ = actualHopfBaseCurvature (actualHopfRound (G z)) U V :=
      congrArg₂ (fun p q : ℂ => actualHopfBaseCurvature (actualHopfRound (G z)) p q) hu hv
    _ = _ := congrArg (fun b : HopfS2 => actualHopfBaseCurvature b U V) hz

#print axioms actualHopfGaugeStereoArgument_contDiffAt
#print axioms actualHopfGaugeClockCoeff_on_window
#print axioms actualHopfGaugeClockExterior_eq_original
#print axioms actualHopfGaugeClockExterior_eq_actual_beta
#print axioms actualHopfGaugeInverse_preserves_actual_beta

end CannasHarness.Chapter25ActualHopfNativeGaugeCurvature
