import CannasHarness.Chapter30ActualSignedClockModelFactors
import CannasHarness.Chapter30ActualPrincipalClockNondegeneracy
import CannasHarness.Chapter30ActualNativePencilUniformTime

/-! For the actual signed total-space pencil, fixed-clock restriction
gives the true reduced pencil and the generator contracts to +dt.
One cannot obtain the ambient pencil by comparing reduced spaces
without also checking this mixed physical-clock term. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch27NativePullback
open Ch30FiniteCoverVolume Ch16LocalExteriorCalculus Ch30ActualJointPencil
open Ch30ActualReferenceTopFrame
variable {F E P Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace Q] [ChartedSpace E Q]
local notation "IP" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,F×ℝ)
local notation "IK" => 𝓘(ℝ,E×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)
local notation:max "Base(" r ")" => Q×Clock(r)

def actualNativeSignedClockPencil {r : ℝ} (π : P→Q) (W : Form E Q 2) (α : Form F P 1)
    (Γ : Form (E×ℝ) (Base(r)) 2) (s : ℝ) : Form (F×ℝ) (Band(r)) 2 :=
  actualNativeSignedClockModel r π W α+
    s • Form.pullback (E:=F×ℝ) (actualNativeStockClockProjection π r)
      (Γ-Form.pullback (E:=E×ℝ) (Prod.fst:Base(r)→Q) W)

theorem actual_native_signed_clock_pencil_zero {r : ℝ}
    (π : P→Q) (W : Form E Q 2) (α : Form F P 1) (Γ : Form (E×ℝ) (Base(r)) 2) :
    actualNativeSignedClockPencil π W α Γ 0=actualNativeSignedClockModel r π W α := by
  rw [actualNativeSignedClockPencil,zero_smul,add_zero]

theorem actual_native_signed_clock_pencil_symplectic_endpoint_formula
    {H M : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace M] [ChartedSpace H M]
    {r : ℝ} (π : P→Q) (hπ : ContMDiff IP IQ ∞ π) (W : Form E Q 2)
    (α : Form F P 1) (Γ : Form (E×ℝ) (Base(r)) 2)
    (φ : Band(r)→M) (ambient : Form H M 2)
    (hΓ : Form.pullback (E:=F×ℝ) (actualNativeStockClockProjection π r) Γ=
      actualNativeBandBasicCoupling r φ ambient α) :
    actualNativeSignedClockPencil π W α Γ 1=Form.pullback (E:=F×ℝ) φ ambient := by
  rw [actualNativeSignedClockPencil,one_smul,actual_native_signed_model_pullback_sub,hΓ,
    actualNativeBandBasicCoupling,actualNativeSignedClockModel]
  rw [←actual_native_cover_form_pullback_comp (actualNativeStockClockProjection π r)
    (Prod.fst : Base(r)→Q) (actual_native_stock_clock_projection_smooth hπ r)
    (actual_native_stock_clock_first_smooth r),
    show (Prod.fst : Base(r)→Q) ∘ actualNativeStockClockProjection π r=
      (fun x : Band(r)=>π x.1) from rfl]
  abel

theorem actual_signed_clock_section_derivative {r : ℝ}
    (t : Clock(r)) (p : P) :
    (show F→L[ℝ](F×ℝ) from mfderiv IP IJ (actualNativeClockSection (P:=P) t) p)=
      ContinuousLinearMap.inl ℝ F ℝ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_prod_left

private theorem actual_native_signed_fixed_clock_horizontal_pullback {r : ℝ}
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π) (W : Form E Q 2) (t : Clock(r)) :
    Form.pullback (E:=F) (actualNativeClockSection t)
      (Form.pullback (E:=F×ℝ) (fun x : Band(r)=>π x.1) W)=Form.pullback π W := by
  rw [←actual_native_cover_form_pullback_comp (actualNativeClockSection t)
    (fun x : Band(r)=>π x.1) (actual_native_clock_section_smooth t)
    (hπ.comp (actual_native_stock_clock_first_smooth r))]
  rfl

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

theorem actual_native_signed_pencil_fixed_clock {r : ℝ}
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π)
    (W β : Form E Q 2) (α : Form F P 1) (hα : α.IsSmooth)
    (hβ : Form.exteriorDerivative α=Form.pullback (E:=F) π β)
    (Γ : Form (E×ℝ) (Base(r)) 2) (s : ℝ) (t : Clock(r)) :
    Form.pullback (E:=F) (actualNativeClockSection t) (actualNativeSignedClockPencil π W α Γ s)=
      Form.pullback (E:=F) π (actualNativeClockRelativePencil W β Γ s t) := by
  rw [actualNativeSignedClockPencil,actualNativeSignedClockModel,
    actual_native_basic_pullback_add,actual_native_signed_model_pullback_sub,
    actual_native_signed_fixed_clock_horizontal_pullback π hπ W,
    actual_native_fixed_clock_exterior_correction t α hα,hβ,
    actual_native_fixed_clock_pullback_const_smul,
    ←actual_native_fixed_clock_projection_commutes t π hπ,
    actual_native_signed_model_pullback_sub,
    actualNativeClockRelativePencil,actual_native_basic_pullback_add,
    actual_native_signed_model_pullback_sub π W (t.val • β),
    actual_native_fixed_clock_pullback_const_smul π t.val β,
    actual_native_fixed_clock_pullback_const_smul π s
      (Form.pullback (E:=E) (actualNativeClockSection t) Γ-W),
    actual_native_signed_model_pullback_sub π
      (Form.pullback (E:=E) (actualNativeClockSection t) Γ) W]
  rw [←actual_native_cover_form_pullback_comp (actualNativeClockSection t)
    (Prod.fst : Base(r)→Q) (actual_native_clock_section_smooth t)
    (actual_native_stock_clock_first_smooth r)]
  change _ + s • (Form.pullback π (Form.pullback (E:=E) (actualNativeClockSection t) Γ)-
    Form.pullback (E:=F) π (Form.pullback (id:Q→Q) W))=_
  rw [actual_native_fixed_clock_pullback_id]

theorem actual_native_signed_pencil_positive_clock_contraction {r : ℝ}
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π)
    (act : SmoothAction StockCircleModel Circle F P) (hI : ∀ g p,π (act.action g p)=π p)
    (W β : Form E Q 2) (α : Form F P 1) (hα : α.IsSmooth)
    (hβ : Form.exteriorDerivative α=Form.pullback (E:=F) π β)
    (hNorm : BookNativePeriodOneAlphaNormalized act α)
    (Γ : Form (E×ℝ) (Base(r)) 2) (s : ℝ) (x : Band(r)) (v : F×ℝ) :
    Form.eval₂ (actualNativeSignedClockPencil π W α Γ s) x
      (actualNativeStockBandOrbitJet (F:=F×ℝ) (actualNativeStockClockAction act r) x) v=v.2 := by
  let X := actualNativeStockBandOrbitJet (F:=F) act x.1
  let V := actualNativeStockBandOrbitJet (F:=F×ℝ) (actualNativeStockClockAction act r) x
  let Q := actualNativeStockClockProjection π r
  let Δ := Γ-Form.pullback (E:=E×ℝ) (Prod.fst:Base(r)→_) W
  have hV : V=(X,0) := actual_native_stock_clock_orbit_jet act r x
  have hX : (show F→L[ℝ]E from mfderiv IP IQ π x.1) X=0 :=
    actual_native_stock_band_invariant_jet_zero act π hπ hI x.1
  have hAz (B : Form E _ 2) : Form.eval₂ (Form.pullback (E:=F) π B) x.1 X v.1=0 := by
    rw [book_native_eval_two_form_pullback,hX]
    exact (B (π x.1)).map_coord_zero (0:Fin 2) rfl
  have hQInv : ∀ g y,Q ((actualNativeStockClockAction act r).action g y)=Q y :=
    fun g y=>Prod.ext (hI g y.1) rfl
  have hV₀ : (show (F×ℝ)→L[ℝ](E×ℝ) from mfderiv IJ IK Q x) V=0 :=
    actual_native_stock_band_invariant_jet_zero _ _
      (actual_native_stock_clock_projection_smooth hπ r) hQInv x
  have hD : Form.eval₂ (Form.pullback (E:=F×ℝ) Q Δ) x V v=0 := by
    rw [book_native_eval_two_form_pullback,hV₀]
    exact (Δ (Q x)).map_coord_zero (0:Fin 2) rfl
  change Form.eval₂ (actualNativeSignedClockModel r π W α) x V v+
    s*Form.eval₂ (Form.pullback (E:=F×ℝ) Q Δ) x V v=v.2
  rw [hD,mul_zero,add_zero,hV,actual_native_signed_clock_model_factors π hπ W β α hα hβ,
    hAz W,hAz β]
  have hN : Form.eval₁ α x.1 X=1 := hNorm x.1
  simp [hN]

#print axioms actual_native_signed_clock_pencil_symplectic_endpoint_formula
#print axioms actual_signed_clock_section_derivative
#print axioms actual_native_signed_pencil_fixed_clock
#print axioms actual_native_signed_pencil_positive_clock_contraction
end CannasHarness.Smooth.Ch30ActualFullSignedBand
