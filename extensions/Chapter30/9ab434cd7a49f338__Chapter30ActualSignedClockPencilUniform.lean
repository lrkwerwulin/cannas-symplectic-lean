import CannasHarness.Chapter30ActualSignedClockPencilSlice

/-! Uniform true ambient nondegeneracy on a smaller physical band,
including the entire bounded Moser time, from the actual reduced
pencil, true principal tangent kernel and positive clock block. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
noncomputable section
open Set Function Topology Manifold Module
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch27NativePullback
open Ch30FiniteCoverVolume Ch16LocalExteriorCalculus Ch30ActualJointPencil
open Ch30ActualReferenceTopFrame Ch30LiteralLiouville
variable {F E P Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace Q] [ChartedSpace E Q]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "IP" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,F×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)
local notation:max "Base(" r ")" => Q×Clock(r)
variable {π : P→Q} {act : SmoothAction StockCircleModel Circle F P}

theorem actual_native_signed_clock_pencil_nondegenerate_at {r : ℝ}
    (A : BookNativeStockCircleAtlas (E:=E) π act) (hInv : ∀ g p,π (act.action g p)=π p)
    (hDim : Module.finrank ℝ F=1+Module.finrank ℝ E)
    (W β : Form E Q 2) (α : Form F P 1) (hα : α.IsSmooth)
    (hβ : Form.exteriorDerivative α=Form.pullback (E:=F) π β)
    (hNorm : BookNativePeriodOneAlphaNormalized act α)
    (Γ : Form (E×ℝ) (Base(r)) 2) (s : ℝ) (x : Band(r))
    (hN : actualNativeTwoAtNondegenerate (actualNativeClockRelativePencil W β Γ s x.2) (π x.1)) :
    actualNativeTwoAtNondegenerate (actualNativeSignedClockPencil π W α Γ s) x := by
  let X := bookNativePrincipalVertical act x.1
  let d : F→L[ℝ]E := mfderiv IP IQ π x.1
  let Ω := actualNativeSignedClockPencil π W α Γ s
  let B := actualNativeClockRelativePencil W β Γ s x.2
  obtain ⟨hJ,hK⟩ := actual_native_principal_projection_orbit_kernel A hInv hDim α hNorm x.1
  have hM (v : F×ℝ) : Form.eval₂ Ω x (X,0) v=v.2 := by
    have h := actual_native_signed_pencil_positive_clock_contraction π A.projectionSmooth act hInv
      W β α hα hβ hNorm Γ s x v
    rw [actual_native_stock_clock_orbit_jet] at h
    exact h
  have hF (u v : F) : Form.eval₂ Ω x (u,0) (v,0)=Form.eval₂ B (π x.1) (d u) (d v) := by
    have h := congrArg (fun T : Form F P 2=>Form.eval₂ T x.1 u v)
      (actual_native_signed_pencil_fixed_clock π A.projectionSmooth W β α hα hβ Γ s x.2)
    change Form.eval₂ (Form.pullback (E:=F) (actualNativeClockSection x.2) Ω) x.1 u v=
      Form.eval₂ (Form.pullback (E:=F) π B) x.1 u v at h
    rw [book_native_eval_two_form_pullback,book_native_eval_two_form_pullback,
      actual_signed_clock_section_derivative] at h
    exact h
  exact actual_signed_clock_nd_of_orbit_kernel (E:=E) (F:=F) (Ω x) (B (π x.1)) d X hJ
    (fun v hv=>(hK v).mp hv) hM hF hN

variable [IsManifold 𝓘(ℝ,E) ∞ Q] [CompactSpace Q]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One actual uniform physical radius for the same total product
and the same interpolation, rather than radii chosen independently
for each clock or representative. -/
theorem exists_actual_signed_clock_pencil_uniform_nd {r : ℝ} (hr : 0<r)
    (A : BookNativeStockCircleAtlas (E:=E) π act) (hInv : ∀ g p,π (act.action g p)=π p)
    (hDim : ∀ _ : Q, Module.finrank ℝ F=1+Module.finrank ℝ E)
    (b : Basis ι ℝ E) (W : SymplecticForm E Q) (β : Form E Q 2) (hβS : β.IsSmooth)
    (α : Form F P 1) (hα : α.IsSmooth) (hβ : Form.exteriorDerivative α=Form.pullback (E:=F) π β)
    (hNorm : BookNativePeriodOneAlphaNormalized act α)
    (Γ : Form (E×ℝ) (Base(r)) 2) (hΓ : Γ.IsSmooth)
    (h₀ : Form.pullback (E:=E) (actualNativeClockSection (bookNativeBandZero r hr)) Γ=W.form) :
    ∃ ε : ℝ,0<ε ∧ ε<r ∧ ∀ s∈Icc (-1:ℝ) 2,∀ x : Band(r),|x.2.val|<ε →
      actualNativeTwoAtNondegenerate (actualNativeSignedClockPencil π W.form α Γ s) x := by
  obtain ⟨ε,hp,hr',hR⟩ := exists_actual_native_clock_pencil_uniform_nondegenerate hr b W β hβS Γ hΓ h₀
  refine ⟨ε,hp,hr',?_⟩
  intro s hs x hx
  exact actual_native_signed_clock_pencil_nondegenerate_at A hInv (hDim (π x.1)) W.form β α hα hβ
    hNorm Γ s x (hR x.2 hx s hs (π x.1))

#print axioms actual_native_signed_clock_pencil_nondegenerate_at
#print axioms exists_actual_signed_clock_pencil_uniform_nd
end CannasHarness.Smooth.Ch30ActualFullSignedBand
