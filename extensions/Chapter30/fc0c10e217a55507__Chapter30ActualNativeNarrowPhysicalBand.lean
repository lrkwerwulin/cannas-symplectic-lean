import CannasHarness.Chapter30ActualSignedClockModelFactors

/-! Restriction to the same original open product, with the same
signed real physical clock and all original tangent coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand

variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
local notation "VM" => (F×ℝ)
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,VM)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)

def actualNativeNarrowClockIncl {a r : ℝ} (h : a≤r) (t : Clock(a)) : Clock(r) :=
  ⟨t.val,⟨(neg_le_neg h).trans_lt t.property.1,t.property.2.trans_le h⟩⟩

/-- Same first component and literal same physical real value;
this is not a reparametrization of the model clock. -/
def actualNativeNarrowBandIncl {a r : ℝ} (h : a≤r) (x : Band(a)) : Band(r) :=
  (x.1,actualNativeNarrowClockIncl h x.2)

theorem actual_native_narrow_band_incl_smooth {a r : ℝ} (h : a≤r) :
    ContMDiff IJ IJ ∞ (actualNativeNarrowBandIncl (P:=P) h) := by
  have hS : ContMDiff IJ IR ∞ (fun x : Band(a)=>actualNativeNarrowClockIncl h x.2) := by
    apply (ContMDiff.subtypeVal_comp_iff (Clock(r)) _).mp
    exact actual_native_stock_clock_time_smooth a
  have hF := actual_native_stock_clock_first_smooth (F:=F) (P:=P) a
  rw [modelWithCornersSelf_prod] at hF hS ⊢
  exact hF.prodMk hS

theorem actual_native_narrow_band_incl_jet {a r : ℝ} (h : a≤r) (x : Band(a)) :
    (show VM→L[ℝ]VM from mfderiv IJ IJ (actualNativeNarrowBandIncl (P:=P) h) x)=
      ContinuousLinearMap.id ℝ VM := by
  let J := actualNativeNarrowBandIncl (P:=P) h
  let D : VM→L[ℝ]VM := mfderiv IJ IJ J x
  let k (r : ℝ) (z : Band(r)) : ℝ := z.2.val
  have hJ := (actual_native_narrow_band_incl_smooth (F:=F) (P:=P) h).mdifferentiableAt (by simp) (x:=x)
  have hD₁ := mfderiv_comp x
    ((actual_native_stock_clock_first_smooth (F:=F) (P:=P) r).mdifferentiableAt (by simp) (x:=J x)) hJ
  change (show VM→L[ℝ]F from mfderiv IJ IP ((Prod.fst:Band(r)→P) ∘ J) x)=
    (show VM→L[ℝ]F from mfderiv IJ IP (Prod.fst:Band(r)→P) (J x)).comp D at hD₁
  rw [show (Prod.fst:Band(r)→P) ∘ J=(Prod.fst:Band(a)→P) from rfl,
    actual_signed_clock_first_derivative,actual_signed_clock_first_derivative] at hD₁
  have hD₂ := mfderiv_comp x
    ((actual_native_stock_clock_time_smooth (F:=F) (P:=P) r).mdifferentiableAt (by simp) (x:=J x)) hJ
  change (show VM→L[ℝ]ℝ from mfderiv IJ IR (k r ∘ J) x)=
    (show VM→L[ℝ]ℝ from mfderiv IJ IR (k r) (J x)).comp D at hD₂
  rw [show k r ∘ J=k a from rfl,
    show (mfderiv IJ IR (k a) x:VM→L[ℝ]ℝ)=_ from actual_signed_clock_value_derivative x,
    show (mfderiv IJ IR (k r) (J x):VM→L[ℝ]ℝ)=_ from actual_signed_clock_value_derivative (J x)] at hD₂
  apply ContinuousLinearMap.ext
  intro v
  exact Prod.ext (DFunLike.congr_fun hD₁ v).symm (DFunLike.congr_fun hD₂ v).symm

theorem actual_native_narrow_band_pullback_at {a r : ℝ} (h : a≤r) {k : ℕ}
    (W : Form VM (Band(r)) k) (x : Band(a)) :
    Form.pullback (E:=VM) (actualNativeNarrowBandIncl h) W x=W (actualNativeNarrowBandIncl h x) := by
  let J := actualNativeNarrowBandIncl (P:=P) h
  let D : VM→L[ℝ]VM := mfderiv IJ IJ J x
  change (show VM [⋀^Fin k]→L[ℝ]ℝ from Form.pullback (E:=VM) J W x)=
    (show VM [⋀^Fin k]→L[ℝ]ℝ from W (J x))
  apply ContinuousAlternatingMap.ext
  intro u
  change W (J x) (D ∘ u)=W (J x) u
  have he : D=ContinuousLinearMap.id ℝ VM := actual_native_narrow_band_incl_jet h x
  rw [he]
  rfl

theorem actual_native_narrow_band_stock_action_commutes {a r : ℝ} (h : a≤r)
    (act : SmoothAction StockCircleModel Circle F P) (g : Circle) :
    actualNativeNarrowBandIncl h ∘ (actualNativeStockClockAction act a).action g =
      (actualNativeStockClockAction act r).action g ∘ actualNativeNarrowBandIncl h :=
  rfl

theorem actual_native_narrow_band_stock_action_tangent_commutes {a r : ℝ} (h : a≤r)
    (act : SmoothAction StockCircleModel Circle F P) (x : Band(a)) :
    actualNativeStockBandOrbitJet (F:=VM) (actualNativeStockClockAction act a) x =
      actualNativeStockBandOrbitJet (F:=VM) (actualNativeStockClockAction act r) (actualNativeNarrowBandIncl h x) := by
  rw [actual_native_stock_clock_orbit_jet,actual_native_stock_clock_orbit_jet]
  rfl

#print axioms actual_native_narrow_band_incl_smooth
#print axioms actual_native_narrow_band_incl_jet
#print axioms actual_native_narrow_band_pullback_at
#print axioms actual_native_narrow_band_stock_action_tangent_commutes
end CannasHarness.Smooth.Ch30ActualFullSignedBand
