import CannasHarness.Chapter30ActualNativeFullClockRelativePrimitive

/-! The book's signed coupling on the actual native P × open clock.
The true affine difference is exact, on the full product, with its
primitive pulled back along the original principal projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualBasicBand Ch27NativePullback
open Ch30FiniteCoverVolume Ch16LocalExteriorCalculus

variable {E F H M P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace Q] [ChartedSpace H Q]
local notation "IP" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,F×ℝ)
local notation "IK" => 𝓘(ℝ,H×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Total(" r ")" => P×Clock(r)
local notation:max "Base(" r ")" => Q×Clock(r)

/-- Literal signed model `π*ω₀ − d(x α)` in the book's left,
period-one convention. No ambient symplectomorphism or exactness
claim is made by this definition. -/
def actualNativeSignedClockModel (r : ℝ) (π : P→Q) (ω₀ : Form H Q 2)
    (α : Form F P 1) : Form (F×ℝ) (Total(r)) 2 :=
  Form.pullback (E:=F×ℝ) (fun x : Total(r)=>π x.1) ω₀-
    Form.exteriorDerivative (actualNativeBandClockWeightedConnection r α)

/-- The actual primitive is the pullback of an actual primitive on
the full base band, not separate choices on its physical levels. -/
def actualNativeFullSignedClockPrimitive {r : ℝ} [FiniteDimensional ℝ H]
    [IsManifold IQ ∞ Q] (π : P→Q) (Γ : Form (H×ℝ) (Base(r)) 2) :
    Form (F×ℝ) (Total(r)) 1 :=
  Form.pullback (actualNativeStockClockProjection π r) (actualNativeFullClockPrimitive Γ)

theorem actual_native_signed_model_pullback_sub {k : ℕ}
    (f : P→Q) (A B : Form H Q k) :
    Form.pullback (E:=F) f (A-B)=Form.pullback f A-Form.pullback f B := by
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
  [IsManifold 𝓘(ℝ,F) ∞ P] [IsManifold 𝓘(ℝ,H) ∞ Q]

omit [FiniteDimensional ℝ F] [IsManifold IP ∞ P] in
theorem actual_native_full_signed_primitive_at_zero {r : ℝ} (hr : 0<r)
    (π : P→Q) (Γ : Form (H×ℝ) (Base(r)) 2) (p : P) :
    actualNativeFullSignedClockPrimitive (F:=F) π Γ (p,bookNativeBandZero r hr)=0 := by
  apply ContinuousAlternatingMap.ext
  intro u
  change actualNativeFullClockPrimitive Γ (π p,bookNativeBandZero r hr) _=0
  rw [show (π p,bookNativeBandZero r hr) = actualNativeClockSection (bookNativeBandZero r hr) (π p) from rfl,
    actual_native_full_clock_primitive_at_zero hr Γ]
  rfl

/-- Exact full comparison, before a Moser conjugacy is attempted.
The sign is `dlam = φ*ω − σ`, with lam vanishing as an ambient
covector at every point of the same original zero section. -/
theorem actual_native_full_signed_primitive_exact {r : ℝ} (hr : 0<r)
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π)
    (φ : Total(r)→M) (ambient : Form E M 2) (ω₀ : Form H Q 2)
    (α : Form F P 1) (Γ : Form (H×ℝ) (Base(r)) 2)
    (hS : Γ.IsSmooth) (hC : Γ.IsClosed)
    (hΓ : Form.pullback (E:=F×ℝ) (actualNativeStockClockProjection π r) Γ=
      actualNativeBandBasicCoupling r φ ambient α)
    (h₀ : Form.pullback (E:=H) (actualNativeClockSection (bookNativeBandZero r hr)) Γ=ω₀) :
    let lam := actualNativeFullSignedClockPrimitive (F:=F) π Γ
    lam.IsSmooth ∧ Form.exteriorDerivative lam=
      Form.pullback φ ambient-actualNativeSignedClockModel r π ω₀ α := by
  let f := actualNativeStockClockProjection π r
  let A := actualNativeFullClockPrimitive Γ
  have hf : ContMDiff IJ IK ∞ f := actual_native_stock_clock_projection_smooth hπ r
  have hA : A.IsSmooth := actual_native_full_clock_primitive_smooth Γ hS
  refine ⟨native_pullback_smooth f hf A hA,?_⟩
  have hN : Form.exteriorDerivative (Form.pullback (E:=F×ℝ) f A)=
      Form.pullback f (Form.exteriorDerivative A) := by
    funext z
    exact exteriorDerivative_pullback_onOpen f isOpen_univ hf.contMDiffOn A hA z (mem_univ _)
  have hE : Form.exteriorDerivative A=Γ-Form.pullback (E:=H×ℝ) (Prod.fst:Base(r)→Q) ω₀ := by
    rw [show A=actualNativeFullClockPrimitive Γ from rfl,
      actual_native_full_clock_primitive_exterior hr Γ hS hC,h₀]
  have hP : Form.pullback (E:=F×ℝ) (fun x : Total(r)=>π x.1) ω₀=
      Form.pullback (E:=F×ℝ) f (Form.pullback (E:=H×ℝ) (Prod.fst:Base(r)→Q) ω₀) :=
    actual_native_cover_form_pullback_comp f Prod.fst hf (actual_native_stock_clock_first_smooth r) ω₀
  change Form.exteriorDerivative (Form.pullback f A)=_
  rw [hN,hE,actual_native_signed_model_pullback_sub,show Form.pullback (E:=F×ℝ) f Γ=
    actualNativeBandBasicCoupling r φ ambient α from hΓ,←hP,actualNativeSignedClockModel,actualNativeBandBasicCoupling]
  abel

omit [FiniteDimensional ℝ F] [IsManifold IP ∞ P] in
theorem actual_native_full_signed_primitive_horizontal {r : ℝ}
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π)
    (act : SmoothAction StockCircleModel Circle F P)
    (hInv : ∀ g p,π (act.action g p)=π p)
    (Γ : Form (H×ℝ) (Base(r)) 2) (z : Total(r)) :
    Form.eval₁ (actualNativeFullSignedClockPrimitive (F:=F) π Γ) z
      (actualNativeStockBandOrbitJet (F:=F×ℝ) (actualNativeStockClockAction act r) z)=0 := by
  unfold actualNativeFullSignedClockPrimitive
  rw [book_native_eval_one_pullback]
  have hp : ∀ g x,actualNativeStockClockProjection π r ((actualNativeStockClockAction act r).action g x)=
      actualNativeStockClockProjection π r x := fun g x=>Prod.ext (hInv g x.1) rfl
  rw [actual_native_stock_band_invariant_jet_zero _ _
    (actual_native_stock_clock_projection_smooth hπ r) hp z]
  exact (actualNativeFullClockPrimitive Γ (actualNativeStockClockProjection π r z)).map_coord_zero
    (0:Fin 1) rfl

omit [FiniteDimensional ℝ F] [IsManifold IP ∞ P] in
theorem actual_native_full_signed_primitive_invariant {r : ℝ}
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π)
    (act : SmoothAction StockCircleModel Circle F P)
    (hInv : ∀ g p,π (act.action g p)=π p)
    (Γ : Form (H×ℝ) (Base(r)) 2) (g : Circle) :
    Form.pullback ((actualNativeStockClockAction act r).action g)
      (actualNativeFullSignedClockPrimitive (F:=F) π Γ)=actualNativeFullSignedClockPrimitive (F:=F) π Γ := by
  let f := (actualNativeStockClockAction act r).action g
  let p := actualNativeStockClockProjection π r
  let A := actualNativeFullClockPrimitive Γ
  change Form.pullback f (Form.pullback p A)=Form.pullback p A
  have he : p ∘ f=p := funext fun x=>Prod.ext (hInv g x.1) rfl
  rw [←actual_native_cover_form_pullback_comp f p
    (actual_native_stock_band_action_element_smooth _ g)
    (actual_native_stock_clock_projection_smooth hπ r),he]

#print axioms actualNativeSignedClockModel
#print axioms actual_native_full_signed_primitive_at_zero
#print axioms actual_native_full_signed_primitive_exact
#print axioms actual_native_full_signed_primitive_horizontal
#print axioms actual_native_full_signed_primitive_invariant
end CannasHarness.Smooth.Ch30ActualFullSignedBand
