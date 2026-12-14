import CannasHarness.Chapter30ActualNativeNarrowPhysicalBand
import CannasHarness.Chapter30ActualHorizontalMoserInverse
import CannasHarness.Chapter30ActualCompactSignedMoserSuspension

/-! Exact affine Moser data on one actual narrow physical band.
Joint chart smoothness, closedness, differentiation, and finite
phase covariance are consequences, not supplied deformation laws. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch30FiniteCoverVolume
open Ch30ActualCompactMoser Ch27NativePullback Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow

variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
local notation "VM" => (F×ℝ)
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,VM)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)
local notation "AF" => (VM [⋀^Fin 2]→L[ℝ]ℝ)

def actualNativeAffineClockMoserPair {r : ℝ} (A : Form VM (Band(r)) 2) (lam : Form VM (Band(r)) 1)
    (s : ℝ) : Form VM (Band(r)) 2 :=
  A+(s-1) • Form.exteriorDerivative lam

/-- Exact signed family uses endpoint 1 to construct its closed
coefficients. Geometry supplies the same one-window hypotheses;
none of its actual time/phase flow is a member of this structure. -/
structure ActualNativeClockMoserData (r : ℝ)
    (act : SmoothAction StockCircleModel Circle F P) where
  positive : 0<r
  endpoint : Form VM (Band(r)) 2
  endpointSmooth : endpoint.IsSmooth
  endpointClosed : endpoint.IsClosed
  primitive : Form VM (Band(r)) 1
  primitiveSmooth : primitive.IsSmooth
  nondegenerate : ∀ s∈Icc (-1:ℝ) 2, ∀ x : Band(r),
    actualNativeComparisonPointRadicalZero (actualNativeAffineClockMoserPair endpoint primitive s) x
  clockContraction : ∀ s∈Icc (-1:ℝ) 2, ∀ (x : Band(r)) (v : VM),
    Form.eval₂ (actualNativeAffineClockMoserPair endpoint primitive s) x
      (actualNativeStockBandOrbitJet (F:=VM) (actualNativeStockClockAction act r) x) v=v.2
  primitiveHorizontal : ∀ x : Band(r), Form.eval₁ primitive x
    (actualNativeStockBandOrbitJet (F:=VM) (actualNativeStockClockAction act r) x)=0
  primitiveFixedZero : ∀ p : P,primitive (p,bookNativeBandZero r positive)=0
  primitiveInvariant : ∀ g : Circle,
    Form.pullback (E:=VM) ((actualNativeStockClockAction act r).action g) primitive=primitive
  endpointInvariant : ∀ g : Circle,
    Form.pullback (E:=VM) ((actualNativeStockClockAction act r).action g) endpoint=endpoint

variable {r : ℝ} {act : SmoothAction StockCircleModel Circle F P}
local notation "Data" => ActualNativeClockMoserData r act
local notation:max "Family(" B ")" => actualNativeAffineClockMoserPair (ActualNativeClockMoserData.endpoint (B:Data))
  (ActualNativeClockMoserData.primitive (B:Data))

theorem actual_native_clock_moser_affine_parameter (B : Data) (s : ℝ) (x : Band(r)) :
    HasDerivAt (fun t : ℝ => (show AF from Family(B) t x))
      (show AF from Form.exteriorDerivative B.primitive x) s := by
  let A : AF := B.endpoint x
  let D : AF := Form.exteriorDerivative B.primitive x
  change HasDerivAt (fun t : ℝ=>A+(t-1) • D) D s
  simpa only [id_eq,one_smul] using (((hasDerivAt_id s).sub_const 1).smul_const D).const_add A

variable [IsManifold 𝓘(ℝ,F) ∞ P]

theorem actual_native_clock_moser_affine_chart_joint (B : Data) (p : Band(r)) :
    ContDiffOn ℝ ∞ (fun z : ℝ×VM=>Form.inChart (Family(B) z.1) p z.2)
      (univ ×ˢ (chartAt VM p).target) := by
  let U : Set (ℝ×VM) := univ ×ˢ (chartAt VM p).target
  let D := Form.exteriorDerivative B.primitive
  have hD : D.IsSmooth := exteriorDerivative_isSmooth _ B.primitiveSmooth
  have ht : MapsTo (Prod.snd : ℝ×VM→VM) U (chartAt VM p).target := fun _ hz=>hz.2
  have hA := (B.endpointSmooth p).comp contDiff_snd.contDiffOn ht
  have hB := (hD p).comp contDiff_snd.contDiffOn ht
  have hs : ContDiffOn ℝ ∞ (fun z : ℝ×VM=>z.1-1) U :=
    (contDiff_fst.sub contDiff_const).contDiffOn
  refine (hA.add (hs.smul hB)).congr ?_
  intro z _hz
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem actual_native_clock_moser_affine_time_closed (B : Data) (s : ℝ) (x : Band(r)) :
    Form.exteriorDerivative (Family(B) s) x=0 := by
  let D := Form.exteriorDerivative B.primitive
  have hD : D.IsSmooth := exteriorDerivative_isSmooth _ B.primitiveSmooth
  have hDC : D.IsClosed := exteriorDerivative_isClosed _ B.primitiveSmooth
  let R := (s-1) • D
  have hR : R.IsSmooth := by
    intro p
    have he : Form.inChart R p=fun y=>(s-1) • Form.inChart D p y := by
      funext y
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    rw [he]
    exact (hD p).const_smul _
  have hc : R.IsClosed := by
    apply native_closed_of_exterior_zero _ hR
    intro p
    change Form.exteriorDerivative ((s-1) • D) p=0
    rw [book_native_form_exterior_smul]
    change (s-1) • Form.exteriorDerivative D p=0
    rw [book_native_cech_exterior_at_of_closed D hDC,smul_zero]
  exact book_native_cech_exterior_at_of_closed _
    (actual_native_coupling_add_closed B.endpoint R B.endpointSmooth hR B.endpointClosed hc).2 x

theorem actual_native_clock_moser_affine_phase_invariant (B : Data) (s : ℝ) (g : Circle) :
    Form.pullback (E:=VM) ((actualNativeStockClockAction act r).action g) (Family(B) s)=Family(B) s := by
  let f := (actualNativeStockClockAction act r).action g
  have hf : ContMDiff IJ IJ ∞ f := actual_native_stock_band_action_element_smooth _ g
  have hr : Form.exteriorDerivative (Form.pullback (E:=VM) f B.primitive)=
      Form.pullback (E:=VM) f (Form.exteriorDerivative B.primitive) := by
    funext x
    exact exteriorDerivative_pullback_onOpen f isOpen_univ hf.contMDiffOn _ B.primitiveSmooth x (mem_univ x)
  change Form.pullback (E:=VM) f (B.endpoint+(s-1) • Form.exteriorDerivative B.primitive)=_
  rw [actual_native_basic_pullback_add,actual_native_fixed_clock_pullback_const_smul,←hr,
    show Form.pullback (E:=VM) f B.primitive=B.primitive from B.primitiveInvariant g,
    show Form.pullback (E:=VM) f B.endpoint=B.endpoint from B.endpointInvariant g]
  rfl

#print axioms actual_native_clock_moser_affine_parameter
#print axioms actual_native_clock_moser_affine_chart_joint
#print axioms actual_native_clock_moser_affine_time_closed
#print axioms actual_native_clock_moser_affine_phase_invariant
end CannasHarness.Smooth.Ch30ActualFullSignedBand
