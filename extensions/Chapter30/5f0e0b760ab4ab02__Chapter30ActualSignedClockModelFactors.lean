import CannasHarness.Chapter30ActualNativeSignedBandModel

/-! Precise B(v,u) of the literal signed whole-space model,
including both mixed terms and the true open-clock derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch27NativePullback
open Ch30FiniteCoverVolume Ch16LocalExteriorCalculus
variable {F E P Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace Q] [ChartedSpace E Q]
local notation "IP" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,F×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)

private theorem actual_signed_clock_open_value_derivative {r : ℝ} (x : Clock(r)) :
    HasMFDerivAt IR IR (Subtype.val : Clock(r)→ℝ) x (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hx : extChartAt IR x x=x.val := rfl
  rw [hx,ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ]
  have he : writtenInExtChartAt IR IR x (Subtype.val : Clock(r)→ℝ)=ᶠ[𝓝 x.val] id := by
    change (Subtype.val ∘ (chartAt ℝ x).symm)=ᶠ[𝓝 x.val] id
    exact (Opens.chartAt_subtype_val_symm_eventuallyEq (H:=ℝ) (BookNativeMomentClock r) (x:=x)).symm
  exact (hasFDerivAt_id x.val).congr_of_eventuallyEq he

theorem actual_signed_clock_first_derivative {r : ℝ} (x : Band(r)) :
    (show (F×ℝ)→L[ℝ]F from mfderiv IJ IP (Prod.fst : Band(r)→P) x)=
      ContinuousLinearMap.fst ℝ F ℝ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

theorem actual_signed_clock_value_derivative {r : ℝ} (x : Band(r)) :
    (show (F×ℝ)→L[ℝ]ℝ from mfderiv IJ IR (fun p : Band(r)=>p.2.val) x)=
      ContinuousLinearMap.snd ℝ F ℝ := by
  have h := actual_signed_clock_open_value_derivative x.2
  have hS : (show (F×ℝ)→L[ℝ]ℝ from mfderiv IJ IR (Prod.snd : Band(r)→Clock(r)) x)=
      ContinuousLinearMap.snd ℝ F ℝ := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have hB : MDifferentiableAt IJ IR (Prod.snd : Band(r)→Clock(r)) x := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have hd := mfderiv_comp x h.mdifferentiableAt hB
  change (show (F×ℝ)→L[ℝ]ℝ from mfderiv IJ IR (fun p : Band(r)=>p.2.val) x)=
    (show ℝ→L[ℝ]ℝ from mfderiv IR IR (Subtype.val : Clock(r)→ℝ) x.2).comp
      (show (F×ℝ)→L[ℝ]ℝ from mfderiv IJ IR (Prod.snd : Band(r)→Clock(r)) x) at hd
  rw [h.mfderiv,hS,ContinuousLinearMap.id_comp] at hd
  exact hd

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- Whole original open-product identity, with the negative curvature
coefficient and positive `alpha ∧ dt` evaluation in that order. -/
theorem actual_native_signed_clock_model_factors {r : ℝ}
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π) (W β : Form E Q 2)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hβ : Form.exteriorDerivative α=Form.pullback (E:=F) π β)
    (x : Band(r)) (u v : F×ℝ) :
    Form.eval₂ (actualNativeSignedClockModel r π W α) x u v=
      Form.eval₂ (Form.pullback (E:=F) π W) x.1 u.1 v.1-
        x.2.val*Form.eval₂ (Form.pullback (E:=F) π β) x.1 u.1 v.1+
        Form.eval₁ α x.1 u.1*v.2-u.2*Form.eval₁ α x.1 v.1 := by
  let p : Band(r)→P := Prod.fst
  let k : Band(r)→ℝ := fun z=>z.2.val
  let A := actualNativeBandReferenceConnection r α
  have hp : ContMDiff IJ IP ∞ p := actual_native_stock_clock_first_smooth r
  have hk : ContMDiff IJ IR ∞ k := actual_native_stock_clock_time_smooth r
  have hA : A.IsSmooth := native_pullback_smooth p hp α hα
  have hD : Form.exteriorDerivative A=Form.pullback (E:=F×ℝ) p (Form.exteriorDerivative α) := by
    funext z
    exact exteriorDerivative_pullback_onOpen p isOpen_univ hp.contMDiffOn α hα z (mem_univ z)
  have hAlpha (y : F×ℝ) : Form.eval₁ A x y=Form.eval₁ α x.1 y.1 := by
    unfold A actualNativeBandReferenceConnection
    rw [book_native_eval_one_pullback,actual_signed_clock_first_derivative]
    rfl
  have hBeta : Form.eval₂ (Form.exteriorDerivative A) x u v=
      Form.eval₂ (Form.pullback (E:=F) π β) x.1 u.1 v.1 := by
    rw [hD,hβ,book_native_eval_two_form_pullback,
      show (mfderiv IJ IP p x : (F×ℝ)→L[ℝ]F)=ContinuousLinearMap.fst ℝ F ℝ from
        actual_signed_clock_first_derivative x]
    rfl
  have hW : Form.eval₂ (Form.pullback (E:=F×ℝ) (π ∘ p) W) x u v=
      Form.eval₂ (Form.pullback (E:=F) π W) x.1 u.1 v.1 := by
    rw [actual_native_cover_form_pullback_comp p π hp hπ,book_native_eval_two_form_pullback,
      show (mfderiv IJ IP p x : (F×ℝ)→L[ℝ]F)=ContinuousLinearMap.fst ℝ F ℝ from
        actual_signed_clock_first_derivative x]
    rfl
  have hL := actual_native_coupling_scaled_one_leibniz k hk A hA x u v
  rw [hAlpha,hAlpha,hBeta,
    show (mfderiv IJ IR k x : (F×ℝ)→L[ℝ]ℝ)=ContinuousLinearMap.snd ℝ F ℝ from
      actual_signed_clock_value_derivative x] at hL
  change Form.eval₂ (Form.pullback (E:=F×ℝ) (π ∘ p) W) x u v-
    Form.eval₂ (Form.exteriorDerivative (fun z=>k z • A z)) x u v=_
  rw [hW,hL]
  change _- (u.2*Form.eval₁ α x.1 v.1-v.2*Form.eval₁ α x.1 u.1+
    x.2.val*Form.eval₂ (Form.pullback (E:=F) π β) x.1 u.1 v.1)=_
  ring

#print axioms actual_signed_clock_value_derivative
#print axioms actual_native_signed_clock_model_factors
end CannasHarness.Smooth.Ch30ActualFullSignedBand
