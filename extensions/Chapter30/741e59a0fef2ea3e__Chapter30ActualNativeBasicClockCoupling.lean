import CannasHarness.Chapter30ActualNativeCouplingLeibniz
import CannasHarness.Chapter30ActualNativeStockClockProduct

/-! On an actual moment-intertwining smooth tube, the corrected form
is literally Phi*omega + d(t pr*alpha). With the original left-action
sign i_X omega = dnu, its hitherto unremoved vertical contraction
cancels with the negative vertical contraction of the added exact
form. The group action and clock are the actual product ones. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3750000
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch27NativePullback Ch16LocalExteriorCalculus
open Ch30ActualFreeOriginalReduction

section PointwiseNaturality
variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,F)

/-- For the true pullback along an equivariant map, invariance on
the target implies genuine invariance on the native source. -/
theorem actual_native_equivariant_pullback_invariant {k : ℕ}
    (act : SmoothAction StockCircleModel Circle E X)
    (act' : SmoothAction StockCircleModel Circle F Y)
    (f : X→Y) (hf : ContMDiff IX IY ∞ f)
    (h : ∀ g x,f (act.action g x)=act'.action g (f x))
    (A : Form F Y k) (hA : ∀ g,Form.pullback (act'.action g) A=A) (g : Circle) :
    Form.pullback (E:=E) (act.action g) (Form.pullback (E:=E) f A)=Form.pullback (E:=E) f A := by
  funext x
  have he : f ∘ act.action g=act'.action g ∘ f := funext (h g)
  have hS := (actual_native_stock_band_action_element_smooth act g).mdifferentiableAt (by simp) (x:=x)
  have hT := (actual_native_stock_band_action_element_smooth act' g).mdifferentiableAt (by simp) (x:=f x)
  calc
    _ = Form.pullback (E:=E) (f∘act.action g) A x :=
      (actual_free_form_pullback_comp_at hS (hf.mdifferentiableAt (by simp)) A).symm
    _ = Form.pullback (E:=E) (act'.action g ∘ f) A x := congrArg (fun h=>Form.pullback (E:=E) h A x) he
    _ = _ := (actual_free_form_pullback_comp_at (hf.mdifferentiableAt (by simp)) hT A).trans
      (congrArg (fun C=>Form.pullback (E:=E) f C x) (hA g))

theorem actual_native_basic_pullback_add {k : ℕ} (f : X→Y) (A B : Form F Y k) :
    Form.pullback (E:=E) f (A+B)=Form.pullback f A+Form.pullback f B := by
  funext p
  ext v
  rfl

end PointwiseNaturality

variable {E F H M P Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace Q] [ChartedSpace H Q]
local notation "IM" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => 𝓘(ℝ,F×ℝ)
local notation:max "Clock(" r ")" => BookNativeMomentClock r
local notation:max "Band(" r ")" => P×Clock(r)

/-- This one-form is the literal projection pullback of the same
fixed reference connection, not a new connection on a substitute core. -/
def actualNativeBandReferenceConnection (r : ℝ) (α : Form F P 1) : Form (F×ℝ) (Band(r)) 1 :=
  Form.pullback (Prod.fst:Band(r)→P) α

def actualNativeBandClockWeightedConnection (r : ℝ) (α : Form F P 1) :
    Form (F×ℝ) (Band(r)) 1 :=
  fun p=>p.2.val • actualNativeBandReferenceConnection r α p

def actualNativeBandBasicCoupling (r : ℝ) (φ : Band(r)→M) (ambientForm : Form E M 2)
    (α : Form F P 1) : Form (F×ℝ) (Band(r)) 2 :=
  Form.pullback φ ambientForm + Form.exteriorDerivative (actualNativeBandClockWeightedConnection r α)

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual correction is exact, so the complete native form is
smooth and closed on the original open product. -/
theorem actual_native_band_basic_coupling_smooth_closed (r : ℝ)
    (φ : Band(r)→M) (hφ : ContMDiff IJ IM ∞ φ) (ambientForm : Form E M 2)
    (hw : ambientForm.IsSmooth) (hc : ambientForm.IsClosed) (α : Form F P 1) (hα : α.IsSmooth) :
    (actualNativeBandBasicCoupling r φ ambientForm α).IsSmooth ∧
      (actualNativeBandBasicCoupling r φ ambientForm α).IsClosed := by
  have hL : (actualNativeBandClockWeightedConnection r α).IsSmooth :=
    actual_native_coupling_scaled_one_smooth _ (actual_native_stock_clock_time_smooth r) _
      (native_pullback_smooth Prod.fst (actual_native_stock_clock_first_smooth r) α hα)
  exact actual_native_coupling_add_closed _ _ (native_pullback_smooth φ hφ ambientForm hw)
    (exteriorDerivative_isSmooth _ hL) (native_pullback_closed φ hφ ambientForm hw hc)
    (exteriorDerivative_isClosed _ hL)

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual ambient Hamiltonian contraction and actual clock
intertwining give the uncorrected form's precise clock covector. -/
theorem actual_native_band_hamiltonian_as_clock (r : ℝ) (φ : Band(r)→M)
    (hφ : ContMDiff IJ IM ∞ φ) (m : M→ℝ) (hm : ContMDiff IM IR ∞ m)
    (hClock : ∀ x : Band(r),m (φ x)=x.2.val)
    (X : M→E) (ambientForm : Form E M 2)
    (hHam : ∀ p (v : E),Form.eval₂ ambientForm p (X p) v=(show E→L[ℝ]ℝ from mfderiv IM IR m p) v)
    (act : SmoothAction StockCircleModel Circle F P)
    (hJet : ∀ x : Band(r),(show (F×ℝ)→L[ℝ]E from mfderiv IJ IM φ x)
      (actualNativeStockBandOrbitJet (F:=F×ℝ) (actualNativeStockClockAction act r) x)=X (φ x))
    (x : Band(r)) (v : F×ℝ) :
    Form.eval₂ (Form.pullback (E:=F×ℝ) φ ambientForm) x
        (actualNativeStockBandOrbitJet (F:=F×ℝ) (actualNativeStockClockAction act r) x) v=
      (show (F×ℝ)→L[ℝ]ℝ from mfderiv IJ IR (fun p : Band(r)=>p.2.val) x) v := by
  have he : m∘φ=(fun p : Band(r)=>p.2.val) := funext hClock
  have hD := mfderiv_comp x (hm.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))
  rw [he] at hD
  rw [book_native_eval_two_form_pullback,hJet,hHam]
  exact (DFunLike.congr_fun hD v).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- True vertical annihilation, with the explicit sign
d(t alpha)(X,v) = -dt(v), not +dt(v). -/
theorem actual_native_band_basic_coupling_horizontal [IsManifold IQ ∞ Q]
    (r : ℝ) (φ : Band(r)→M) (ambientForm : Form E M 2)
    (π : P→Q) (hπ : ContMDiff IP IQ ∞ π) (act : SmoothAction StockCircleModel Circle F P)
    (hInvπ : ∀ g p,π (act.action g p)=π p)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hαX : ∀ p,Form.eval₁ α p (actualNativeStockBandOrbitJet (F:=F) act p)=1)
    (β : Form H Q 2) (hβ : Form.exteriorDerivative α=Form.pullback π β)
    (x : Band(r)) (v : F×ℝ)
    (hωX : Form.eval₂ (Form.pullback (E:=F×ℝ) φ ambientForm) x
        (actualNativeStockBandOrbitJet (F:=F×ℝ) (actualNativeStockClockAction act r) x) v=
      (show (F×ℝ)→L[ℝ]ℝ from mfderiv IJ IR (fun p : Band(r)=>p.2.val) x) v) :
    Form.eval₂ (actualNativeBandBasicCoupling r φ ambientForm α) x
      (actualNativeStockBandOrbitJet (F:=F×ℝ) (actualNativeStockClockAction act r) x) v=0 := by
  let X := actualNativeStockBandOrbitJet (F:=F×ℝ) (actualNativeStockClockAction act r) x
  let k : Band(r)→ℝ := fun p=>p.2.val
  let A := actualNativeBandReferenceConnection r α
  have hF : ContMDiff IJ IP ∞ (Prod.fst:Band(r)→P) := actual_native_stock_clock_first_smooth r
  have hK : ContMDiff IJ IR ∞ k := actual_native_stock_clock_time_smooth r
  have hAS : A.IsSmooth := native_pullback_smooth Prod.fst hF α hα
  have hX : (show (F×ℝ)→L[ℝ]ℝ from mfderiv IJ IR k x) X=0 :=
    actual_native_stock_band_invariant_jet_zero _ k hK (fun _ _=>rfl) x
  have hα1 : Form.eval₁ A x X=1 := by
    unfold A actualNativeBandReferenceConnection
    rw [book_native_eval_one_pullback,actual_native_stock_clock_orbit_first_jet,hαX]
  have hA2 : Form.eval₂ (Form.exteriorDerivative A) x X v=0 := by
    have h := exteriorDerivative_pullback_onOpen (Prod.fst:Band(r)→P) isOpen_univ
      hF.contMDiffOn α hα x (mem_univ x)
    change Form.exteriorDerivative A x=_ at h
    unfold Form.eval₂
    rw [h]
    let j : (F×ℝ)→L[ℝ]F := mfderiv IJ IP (Prod.fst:Band(r)→P) x
    change (Form.exteriorDerivative α x.1) (fun i=>j (![X,v] i))=0
    have hv : (fun i=>j (![X,v] i))=(![j X,j v]:Fin 2→F) := by
      funext i
      fin_cases i <;> rfl
    rw [hv,hβ]
    change Form.eval₂ (Form.pullback π β) x.1 (j X) (j v)=0
    rw [book_native_eval_two_form_pullback,
      show j X=actualNativeStockBandOrbitJet (F:=F) act x.1 from actual_native_stock_clock_orbit_first_jet act r x,
      actual_native_stock_band_invariant_jet_zero act π hπ hInvπ]
    exact (β (π x.1)).toAlternatingMap.map_coord_zero (0:Fin 2) rfl
  have hD := actual_native_coupling_scaled_one_leibniz k hK A hAS x X v
  have hV : Form.eval₂ (Form.exteriorDerivative (actualNativeBandClockWeightedConnection r α)) x X v=
      - (show (F×ℝ)→L[ℝ]ℝ from mfderiv IJ IR k x) v := by
    change Form.eval₂ (Form.exteriorDerivative (fun y=>k y • A y)) x X v=_
    rw [hD,hX,hα1,hA2,zero_mul,mul_one,mul_zero,add_zero,zero_sub]
  change Form.eval₂ (Form.pullback φ ambientForm) x X v+
    Form.eval₂ (Form.exteriorDerivative (actualNativeBandClockWeightedConnection r α)) x X v=0
  rw [hV,hωX,add_neg_cancel]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The same full form is invariant under every actual lifted phase,
not merely its infinitesimal orbit. -/
theorem actual_native_band_basic_coupling_invariant (r : ℝ)
    (φ : Band(r)→M) (hφ : ContMDiff IJ IM ∞ φ)
    (act : SmoothAction StockCircleModel Circle F P) (ambient : SmoothAction StockCircleModel Circle E M)
    (hEq : ∀ g x,φ ((actualNativeStockClockAction act r).action g x)=ambient.action g (φ x))
    (ambientForm : Form E M 2) (hInv : ∀ g,Form.pullback (ambient.action g) ambientForm=ambientForm)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hInvα : ∀ g,Form.pullback (act.action g) α=α) (g : Circle) :
    Form.pullback ((actualNativeStockClockAction act r).action g)
      (actualNativeBandBasicCoupling r φ ambientForm α)=actualNativeBandBasicCoupling r φ ambientForm α := by
  let actP := actualNativeStockClockAction act r
  let T := actP.action g
  let A := actualNativeBandReferenceConnection r α
  let W := actualNativeBandClockWeightedConnection r α
  have hT : ContMDiff IJ IJ ∞ T := actual_native_stock_band_action_element_smooth actP g
  have hp : ContMDiff IJ IP ∞ (Prod.fst:Band(r)→P) := actual_native_stock_clock_first_smooth r
  have hA : Form.pullback T A=A :=
    actual_native_equivariant_pullback_invariant actP act Prod.fst hp (fun _ _=>rfl) α hInvα g
  have hW : Form.pullback T W=W := by
    funext x
    ext v
    have hh := congrArg (fun F : Form (F×ℝ) (Band(r)) 1=>F x v) hA
    change x.2.val * (Form.pullback T A x) v=x.2.val * A x v
    exact congrArg (fun a : ℝ=>x.2.val*a) hh
  have hWS : W.IsSmooth :=
    actual_native_coupling_scaled_one_smooth _ (actual_native_stock_clock_time_smooth r) A
      (native_pullback_smooth Prod.fst hp α hα)
  have hd : Form.pullback T (Form.exteriorDerivative W)=Form.exteriorDerivative W := by
    funext x
    have h := exteriorDerivative_pullback_onOpen T isOpen_univ hT.contMDiffOn W hWS x (mem_univ x)
    rw [hW] at h
    exact h.symm
  unfold actualNativeBandBasicCoupling
  rw [actual_native_basic_pullback_add,hd,
    actual_native_equivariant_pullback_invariant actP ambient φ hφ hEq ambientForm hInv g]

#print axioms actual_native_equivariant_pullback_invariant
#print axioms actual_native_band_basic_coupling_smooth_closed
#print axioms actual_native_band_hamiltonian_as_clock
#print axioms actual_native_band_basic_coupling_horizontal
#print axioms actual_native_band_basic_coupling_invariant
end CannasHarness.Smooth.Ch30ActualBasicBand
