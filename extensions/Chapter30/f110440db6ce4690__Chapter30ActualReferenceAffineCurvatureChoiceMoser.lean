import CannasHarness.Chapter30ActualNativeClockPencilDifferential
import CannasHarness.Chapter30ActualBufferedNativeMoserTransport

/-! A genuine compact native Moser comparison for two cohomologous
curvature forms. The open-clock correction is d(t pr* θ), not
a presumed identification of individual symplectic forms. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 70000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualJointPencil Ch30ActualCompactMoser
open Ch30FiniteCoverVolume

variable {m : ℕ} {Q : Type}
  [TopologicalSpace Q] [ChartedSpace (RealCoordinates (2*m)) Q]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ Q] [T2Space Q] [CompactSpace Q]
local notation "ES" => RealCoordinates (2*m)
local notation "I" => 𝓘(ℝ,ES)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Clock" => BookNativeMomentClock (1:ℝ)
local notation "Band" => Q×Clock

/-- The continuous family is constructed from the exact form on the
actual clock product. The endpoint change is truly symplectic with
respect to the literal two affine forms, for one uniform small clock. -/
theorem exists_actual_native_curvature_choice_affine_moser
    (w : SymplecticForm ES Q)
    (B₀ B₁ : Form ES Q 2) (hB₁s : B₁.IsSmooth) (hB₁c : B₁.IsClosed)
    (θ : Form ES Q 1) (hθ : θ.IsSmooth) (hD : B₁-B₀=Form.exteriorDerivative θ) :
    ∃ ε : ℝ, 0<ε ∧ ε<1 ∧
      ∀ t : ℝ, |t|<ε →
        ∃ (h₀ : (w.form-t • B₀).IsSymplectic) (h₁ : (w.form-t • B₁).IsSymplectic),
          ∃ f : Q ≃ₘ⟮I,I⟯ Q,
            IsSymplectomorphism (⟨w.form-t • B₁,h₁⟩ : SymplecticForm ES Q)
              (⟨w.form-t • B₀,h₀⟩ : SymplecticForm ES Q) f := by
  let Γ : Form (ES×ℝ) Band 2 :=
    actualNativeBandBasicCoupling (1:ℝ) (Prod.fst : Band→Q) w.form θ
  have hp : ContMDiff 𝓘(ℝ,ES×ℝ) I ∞ (Prod.fst : Band→Q) :=
    actual_native_stock_clock_first_smooth 1
  have hΓ := actual_native_band_basic_coupling_smooth_closed 1 Prod.fst hp w.form
    w.isSymplectic.1 w.isSymplectic.2.1 θ hθ
  have hΓs : Γ.IsSmooth := hΓ.1
  have hΓc : Γ.IsClosed := hΓ.2
  have hFixed (a : Clock) :
      Form.pullback (E:=ES) (actualNativeClockSection a) Γ=w.form+a.val • Form.exteriorDerivative θ := by
    let j : Q→Band := actualNativeClockSection a
    have h := actual_native_cover_form_pullback_comp (E:=ES) (F:=ES×ℝ) (B:=ES)
      j (Prod.fst : Band→Q) (actual_native_clock_section_smooth a) hp w.form
    change Form.pullback (E:=ES) (id:Q→Q) w.form=_ at h
    rw [actual_native_fixed_clock_pullback_id] at h
    unfold Γ actualNativeBandBasicCoupling
    rw [actual_native_basic_pullback_add,←h,actual_native_fixed_clock_exterior_correction a θ hθ]
  have hRef : Form.pullback (E:=ES)
      (actualNativeClockSection (bookNativeBandZero 1 (by norm_num))) Γ=w.form := by
    rw [hFixed,show (bookNativeBandZero 1 (by norm_num)).val=0 from rfl,zero_smul,add_zero]
  let b := (EuclideanSpace.basisFun (Fin (2*m)) ℝ).toBasis
  obtain ⟨ε,hε,hr,hND⟩ := exists_actual_native_clock_pencil_uniform_nondegenerate
    (by norm_num : (0:ℝ)<1) b w B₁ hB₁s Γ hΓs hRef
  refine ⟨ε,hε,hr,?_⟩
  intro t ht
  let a : Clock := ⟨t,abs_lt.mp (ht.trans hr)⟩
  let P := fun s : ℝ => actualNativeClockRelativePencil w.form B₁ Γ s a
  have hPs (s : ℝ) : (P s).IsSmooth ∧ (P s).IsClosed :=
    actual_native_clock_relative_pencil_smooth_closed w.form B₁
      w.isSymplectic.1 w.isSymplectic.2.1 hB₁s hB₁c Γ hΓs hΓc s a
  have hJoint (p : Q) := actual_native_clock_relative_pencil_internal_smooth w.form B₁
    w.isSymplectic.1 hB₁s Γ hΓs p a
  have hPz : P 0=w.form-t • B₁ := actual_native_clock_pencil_zero w.form B₁ Γ a
  have hPo : P 1=w.form-t • B₀ := by
    rw [show P 1=Form.pullback (E:=ES) (actualNativeClockSection a) Γ-a.val • B₁ from
      actual_native_clock_pencil_one w.form B₁ Γ a,hFixed,←hD,smul_sub]
    change w.form+(t • B₁-t • B₀)-t • B₁=w.form-t • B₀
    abel
  have hz : (w.form-t • B₁).IsSymplectic :=
    hPz ▸ ⟨(hPs 0).1,(hPs 0).2,hND a ht 0 ⟨by norm_num,by norm_num⟩⟩
  have ho : (w.form-t • B₀).IsSymplectic :=
    hPo ▸ ⟨(hPs 1).1,(hPs 1).2,hND a ht 1 ⟨by norm_num,by norm_num⟩⟩
  let σ : Form ES Q 1 := t • θ
  have hσ : σ.IsSmooth :=
    actual_native_coupling_scaled_one_smooth (fun _ : Q=>t) contMDiff_const θ hθ
  have hEx : Form.pullback (E:=ES) (actualNativeClockSection a) Γ-w.form=
      Form.exteriorDerivative σ := by
    rw [hFixed,show a.val=t from rfl,show σ=t • θ from rfl,book_native_form_exterior_smul]
    abel
  obtain ⟨f,hf⟩ := exists_actual_buffered_native_moser_diffeomorphism P σ hσ hJoint (hND a ht)
    (fun s _ q=>⟨actual_native_closed_two_exterior_zero _ (hPs s).2 q,
      actual_native_clock_pencil_derivative_exact w.form B₁ Γ s a q σ hEx⟩)
  rw [hPo,hPz] at hf
  exact ⟨ho,hz,f,hf⟩

#print axioms exists_actual_native_curvature_choice_affine_moser
end CannasHarness.Smooth.Ch30ActualBasicBand
