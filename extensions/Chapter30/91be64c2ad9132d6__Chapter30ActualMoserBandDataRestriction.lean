import CannasHarness.Chapter30ActualOriginalSignedPhysicalMoserFlow

/-! Restrict the actual signed family and its primitive to the
true unit physical mask. This is one closed affine family on
the smaller original product, not a new Moser problem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch30FiniteCoverVolume
open Ch27NativePullback Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Chapter28ActualNativeMoserInverseField
variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "VM" => (F×ℝ)
local notation "IJ" => 𝓘(ℝ,VM)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)
variable {r a : ℝ} {act : SmoothAction StockCircleModel Circle F P}
local notation "Data" => ActualNativeClockMoserData r act
local notation:max "Family(" B ")" => actualNativeAffineClockMoserPair (ActualNativeClockMoserData.endpoint B)
  (ActualNativeClockMoserData.primitive B)

private theorem actual_native_moser_narrow_affine_pullback
    (B : Data) (h : a≤r) (s : ℝ) :
    actualNativeAffineClockMoserPair
      (Form.pullback (E:=VM) (actualNativeNarrowBandIncl h) B.endpoint)
      (Form.pullback (E:=VM) (actualNativeNarrowBandIncl h) B.primitive) s =
        Form.pullback (E:=VM) (actualNativeNarrowBandIncl h) (Family(B) s) := by
  let J : Band(a)→Band(r) := actualNativeNarrowBandIncl h
  have hJ : ContMDiff IJ IJ ∞ J := actual_native_narrow_band_incl_smooth (F:=F) h
  have he : Form.exteriorDerivative (Form.pullback (E:=VM) J B.primitive)=
      Form.pullback (E:=VM) J (Form.exteriorDerivative B.primitive) := by
    funext q
    exact exteriorDerivative_pullback_onOpen J isOpen_univ hJ.contMDiffOn _ B.primitiveSmooth q (mem_univ _)
  unfold actualNativeAffineClockMoserPair
  rw [actual_native_basic_pullback_add,actual_native_fixed_clock_pullback_const_smul,he]

variable [FiniteDimensional ℝ F]

/-- The narrow form and primitive are literally the original
pullbacks by the clock-preserving inclusion of the same product. -/
def ActualNativeClockMoserData.restrict (B : Data) (ha : 0<a) (h : a≤r) :
    ActualNativeClockMoserData a act := by
  let J : Band(a)→Band(r) := actualNativeNarrowBandIncl h
  have hJ : ContMDiff IJ IJ ∞ J := actual_native_narrow_band_incl_smooth (F:=F) h
  let A := Form.pullback (E:=VM) J B.endpoint
  let lam := Form.pullback (E:=VM) J B.primitive
  let actA := actualNativeStockClockAction act a
  let actR := actualNativeStockClockAction act r
  have hEq (g : Circle) (z : Band(a)) : J (actA.action g z)=actR.action g (J z) :=
    congrFun (actual_native_narrow_band_stock_action_commutes h act g) z
  have hN (s : ℝ) (hs : s∈Icc (-1:ℝ) 2) (x : Band(a)) :
      actualNativeComparisonPointRadicalZero (actualNativeAffineClockMoserPair A lam s) x := by
    rw [actual_native_moser_narrow_affine_pullback B h s]
    change ∀ u : VM,(∀ v : VM, Form.pullback (E:=VM) J (Family(B) s) x ![u,v]=0)→u=0
    rw [actual_native_narrow_band_pullback_at h]
    exact B.nondegenerate s hs (J x)
  have hC (s : ℝ) (hs : s∈Icc (-1:ℝ) 2) (x : Band(a)) (v : VM) :
      Form.eval₂ (actualNativeAffineClockMoserPair A lam s) x
        (actualNativeStockBandOrbitJet (F:=VM) actA x) v=v.2 := by
    rw [actual_native_moser_narrow_affine_pullback B h s]
    change Form.pullback (E:=VM) J (Family(B) s) x ![actualNativeStockBandOrbitJet (F:=VM) actA x,v]=v.2
    rw [actual_native_narrow_band_pullback_at h,actual_native_narrow_band_stock_action_tangent_commutes h]
    exact B.clockContraction s hs (J x) v
  have hH (x : Band(a)) : Form.eval₁ lam x (actualNativeStockBandOrbitJet (F:=VM) actA x)=0 := by
    change Form.pullback (E:=VM) J B.primitive x ![actualNativeStockBandOrbitJet (F:=VM) actA x]=0
    rw [actual_native_narrow_band_pullback_at h,actual_native_narrow_band_stock_action_tangent_commutes h]
    exact B.primitiveHorizontal (J x)
  have hz (p : P) : lam (p,bookNativeBandZero a ha)=0 := by
    change Form.pullback (E:=VM) J B.primitive (p,bookNativeBandZero a ha)=0
    rw [actual_native_narrow_band_pullback_at h]
    change (show VM [⋀^Fin 1]→L[ℝ]ℝ from B.primitive (J (p,bookNativeBandZero a ha)))=0
    rw [show J (p,bookNativeBandZero a ha)=(p,bookNativeBandZero r B.positive) from
      Prod.ext rfl (Subtype.ext rfl)]
    exact B.primitiveFixedZero p
  exact ⟨ha,A,native_pullback_smooth J hJ _ B.endpointSmooth,
    native_pullback_closed J hJ _ B.endpointSmooth B.endpointClosed,
    lam,native_pullback_smooth J hJ _ B.primitiveSmooth,hN,hC,hH,hz,
    actual_native_equivariant_pullback_invariant actA actR J hJ hEq _ B.primitiveInvariant,
    actual_native_equivariant_pullback_invariant actA actR J hJ hEq _ B.endpointInvariant⟩

theorem actual_native_restricted_moser_family_eq (B : Data) (ha : 0<a) (h : a≤r) (s : ℝ) :
    Family(B.restrict ha h) s=
      Form.pullback (E:=VM) (actualNativeNarrowBandIncl h) (Family(B) s) :=
  actual_native_moser_narrow_affine_pullback B h s

theorem actual_native_restricted_moser_inverse_field_eq (B : Data) (ha : 0<a) (h : a≤r)
    (s : ℝ) (x : Band(a)) :
    actualNativeMoserInverseField (Family(B.restrict ha h)) (B.restrict ha h).primitive s x=
      actualNativeMoserInverseField (Family(B)) B.primitive s (actualNativeNarrowBandIncl h x) := by
  have hP : (show VM [⋀^Fin 2]→L[ℝ]ℝ from Family(B.restrict ha h) s x)=
      (show VM [⋀^Fin 2]→L[ℝ]ℝ from Family(B) s (actualNativeNarrowBandIncl h x)) := by
    rw [actual_native_restricted_moser_family_eq]
    exact actual_native_narrow_band_pullback_at h _ x
  have hLam : (show VM [⋀^Fin 1]→L[ℝ]ℝ from (B.restrict ha h).primitive x)=
      (show VM [⋀^Fin 1]→L[ℝ]ℝ from B.primitive (actualNativeNarrowBandIncl h x)) :=
    actual_native_narrow_band_pullback_at h _ x
  change ((show VM [⋀^Fin 2]→L[ℝ]ℝ from Family(B.restrict ha h) s x).curryLeft.inverse
    (-(show VM [⋀^Fin 1]→L[ℝ]ℝ from (B.restrict ha h).primitive x)))=_
  rw [hP,hLam]
  rfl

#print axioms ActualNativeClockMoserData.restrict
#print axioms actual_native_restricted_moser_family_eq
#print axioms actual_native_restricted_moser_inverse_field_eq
end CannasHarness.Smooth.Ch30ActualFullSignedBand
