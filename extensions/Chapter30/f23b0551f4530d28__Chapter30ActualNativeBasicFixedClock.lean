import CannasHarness.Chapter30ActualRankOneOriginalBasicDescent

/-! The honest fixed-time inclusions into the two open products.
On a slice the variable-coefficient connection pulls back to the
actual scalar multiple of the original reference connection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30FiniteCoverVolume Ch27NativePullback
open Ch16LocalExteriorCalculus

variable {E F H M P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace P] [ChartedSpace F P] [TopologicalSpace Q] [ChartedSpace H Q]
local notation "IP" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IM" => 𝓘(ℝ,E)
local notation "IJP" => 𝓘(ℝ,F×ℝ)
local notation "IJQ" => 𝓘(ℝ,H×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)

def actualNativeClockSection {r : ℝ} (t : Clock(r)) (p : P) : Band(r) := (p,t)

theorem actual_native_clock_section_smooth {r : ℝ} (t : Clock(r)) :
    ContMDiff IP IJP ∞ (actualNativeClockSection (P:=P) t) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_id.prodMk contMDiff_const

theorem actual_native_fixed_clock_pullback_const_smul {k : ℕ}
    (f : P→Q) (a : ℝ) (B : Form H Q k) :
    Form.pullback (E:=F) f (a • B)=a • Form.pullback f B := by
  funext p
  ext xs
  rfl

theorem actual_native_fixed_clock_pullback_id {k : ℕ} (A : Form F P k) :
    Form.pullback (id:P→P) A=A := by
  funext p
  ext xs
  change A p ((mfderiv IP IP (id:P→P) p : F→L[ℝ]F) ∘ xs)=A p xs
  rw [mfderiv_id]
  rfl

theorem actual_native_fixed_clock_weighted_connection {r : ℝ} (t : Clock(r))
    (α : Form F P 1) :
    Form.pullback (E:=F) (actualNativeClockSection t) (actualNativeBandClockWeightedConnection r α)=
      t.val • α := by
  let j := actualNativeClockSection (P:=P) t
  have h := actual_native_cover_form_pullback_comp j (Prod.fst : Band(r)→P)
    (actual_native_clock_section_smooth t) (actual_native_stock_clock_first_smooth r) α
  change Form.pullback (id:P→P) α=Form.pullback (E:=F) j (actualNativeBandReferenceConnection r α) at h
  rw [actual_native_fixed_clock_pullback_id] at h
  calc
    _ = t.val • Form.pullback (E:=F) j (actualNativeBandReferenceConnection r α) := by
      funext p
      ext xs
      rfl
    _ = t.val • α := congrArg (t.val • ·) h.symm

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

theorem actual_native_fixed_clock_exterior_correction {r : ℝ} (t : Clock(r))
    (α : Form F P 1) (hα : α.IsSmooth) :
    Form.pullback (E:=F) (actualNativeClockSection t)
        (Form.exteriorDerivative (actualNativeBandClockWeightedConnection r α))=
      t.val • Form.exteriorDerivative α := by
  let W := actualNativeBandClockWeightedConnection r α
  have hW : W.IsSmooth :=
    actual_native_coupling_scaled_one_smooth _ (actual_native_stock_clock_time_smooth r) _
      (native_pullback_smooth Prod.fst (actual_native_stock_clock_first_smooth r) α hα)
  let j := actualNativeClockSection (P:=P) t
  have hn : Form.exteriorDerivative (Form.pullback (E:=F) j W)=
      Form.pullback (E:=F) j (Form.exteriorDerivative W) := by
    funext p
    exact exteriorDerivative_pullback_onOpen j isOpen_univ
      (actual_native_clock_section_smooth t).contMDiffOn W hW p (mem_univ _)
  rw [← hn,actual_native_fixed_clock_weighted_connection,book_native_form_exterior_smul]

omit [FiniteDimensional ℝ F] [IsManifold IP ∞ P] in
theorem actual_native_fixed_clock_projection_commutes {r : ℝ} (t : Clock(r))
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π) (Γ : Form (H×ℝ) (Q×Clock(r)) 2) :
    Form.pullback (E:=F) π (Form.pullback (E:=H) (actualNativeClockSection t) Γ)=
      Form.pullback (E:=F) (actualNativeClockSection t)
        (Form.pullback (E:=F×ℝ) (actualNativeStockClockProjection π r) Γ) := by
  let í := actualNativeClockSection (P:=P) t
  let ĵ := actualNativeClockSection (P:=Q) t
  calc
    _ = Form.pullback (E:=F) (ĵ ∘ π) Γ :=
      (actual_native_cover_form_pullback_comp π ĵ hπ (actual_native_clock_section_smooth t) Γ).symm
    _ = Form.pullback (E:=F) (actualNativeStockClockProjection π r ∘ í) Γ := rfl
    _ = _ := actual_native_cover_form_pullback_comp í (actualNativeStockClockProjection π r)
      (actual_native_clock_section_smooth t) (actual_native_stock_clock_projection_smooth hπ r) Γ

/-- No induced quotient or affine class is assumed. Pulling the
corrected native product form onto the literal, fixed clock produces
the native ambient flow restriction plus the fixed curvature term. -/
theorem actual_native_fixed_clock_basic_form {r : ℝ} (t : Clock(r))
    (φ : Band(r)→M) (hφ : ContMDiff IJP IM ∞ φ) (W : Form E M 2)
    (α : Form F P 1) (hα : α.IsSmooth) (β : Form H Q 2)
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π)
    (hαβ : Form.exteriorDerivative α=Form.pullback (E:=F) π β)
    (Γ : Form (H×ℝ) (Q×Clock(r)) 2)
    (hΓ : Form.pullback (E:=F×ℝ) (actualNativeStockClockProjection π r) Γ=
      actualNativeBandBasicCoupling r φ W α) :
    Form.pullback (E:=F) π (Form.pullback (E:=H) (actualNativeClockSection t) Γ)=
      Form.pullback (E:=F) (fun x : P=>φ (x,t)) W+t.val • Form.pullback π β := by
  rw [actual_native_fixed_clock_projection_commutes t π hπ Γ,hΓ,actualNativeBandBasicCoupling,
    actual_native_basic_pullback_add, actual_native_fixed_clock_exterior_correction t α hα,hαβ]
  rw [← actual_native_cover_form_pullback_comp _ φ (actual_native_clock_section_smooth t) hφ W]
  rfl

#print axioms actualNativeClockSection
#print axioms actual_native_clock_section_smooth
#print axioms actual_native_fixed_clock_pullback_const_smul
#print axioms actual_native_fixed_clock_pullback_id
#print axioms actual_native_fixed_clock_weighted_connection
#print axioms actual_native_fixed_clock_exterior_correction
#print axioms actual_native_fixed_clock_projection_commutes
#print axioms actual_native_fixed_clock_basic_form
end CannasHarness.Smooth.Ch30ActualBasicBand
