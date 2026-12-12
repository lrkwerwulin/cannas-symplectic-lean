import CannasHarness.Chapter28ActualBookPolarSymplecticPullback
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualRegularBookShearTransfer
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28RelativeCornerSymplecticShear

theorem bookPolarAngularFactor_add (x y : ℝ) :
    bookPolarAngularFactor (x+y)=bookPolarAngularFactor x*bookPolarAngularFactor y := by
  rw [bookPolarAngularFactor,bookPolarAngularFactor,bookPolarAngularFactor,mul_add,Circle.exp_add,Circle.coe_mul]

theorem bookPolarScalar_add_angle (b : ℂ) (x d R : ℝ) :
    bookPolarScalar b (x+d,R)=(b*bookPolarAngularFactor d)*bookPolarScalar 1 (x,R) := by
  unfold bookPolarScalar
  dsimp only [Prod.fst,Prod.snd]
  rw [bookPolarAngularFactor_add]
  ring

variable {ι : Type} [Fintype ι]
local notation "V" => (ι→ℝ)
local notation "C" => (ι→ℂ)
local notation "P" => (V×V)

/-- The actual angle shift in the real chart; no tangent-level
identity is asserted before differentiating this map. -/
def actualBookAngleShear (τ : V→V) (p : P) : P := (p.1+τ p.2,p.2)

def actualBookAngleShearCLM (A : V→L[ℝ]V) : P→L[ℝ]P :=
  ((ContinuousLinearMap.fst ℝ V V)+A.comp (ContinuousLinearMap.snd ℝ V V)).prod
    (ContinuousLinearMap.snd ℝ V V)

omit [Fintype ι] in
theorem actualBookAngleShearCLM_apply (A : V→L[ℝ]V) (v : P) :
    actualBookAngleShearCLM A v=cornerAngleShear A v := rfl

theorem actualBookAngleShear_hasFDerivAt (τ : V→V) (p : P) (A : V→L[ℝ]V)
    (hτ : HasFDerivAt τ A p.2) :
    HasFDerivAt (actualBookAngleShear τ) (actualBookAngleShearCLM A) p :=
  (((ContinuousLinearMap.fst ℝ V V).hasFDerivAt).add
    (hτ.comp p (ContinuousLinearMap.snd ℝ V V).hasFDerivAt)).prodMk
      (ContinuousLinearMap.snd ℝ V V).hasFDerivAt

omit [Fintype ι] in
/-- Actual polar conjugacy from literal phase reconstruction. The
pointwise identity also holds at zero, but the chain rule below is
used only where every squared radius is strictly positive. -/
theorem finiteBookPolar_shear_conjugacy
    (F : C→C) (b : C) (a : V→C) (τ : V→V) (p : P)
    (hF : ∀i : ι,F (finiteBookPolar (fun _↦(1:ℂ)) p) i=
      a p.2 i*finiteBookPolar (fun _↦(1:ℂ)) p i)
    (hA : ∀i : ι,b i*bookPolarAngularFactor (τ p.2 i)=a p.2 i) :
    F (finiteBookPolar (fun _↦(1:ℂ)) p)=finiteBookPolar b (actualBookAngleShear τ p) := by
  funext i
  rw [hF i]
  change a p.2 i*bookPolarScalar 1 (p.1 i,p.2 i)=
    bookPolarScalar (b i) (p.1 i+τ p.2 i,p.2 i)
  rw [bookPolarScalar_add_angle,hA i]

/-- Native transfer of the symplectic equality for the actual
complex transition F to the standard angle shift on the positive
interior. The two equal genuine derivatives are obtained by the
chain rule and the pointwise polar conjugacy on an open neighborhood. -/
theorem regularBookShear_preserves_of_actual_transition
    (F : C→C) (b : C) (τ : V→V) (S : Set V) (hS : IsOpen S)
    (p : P) (hpS : p.2∈S) (hp : ∀i,0<p.2 i) (hb : ∀i,‖b i‖=1)
    (B : C→L[ℝ]C) (A : V→L[ℝ]V)
    (hF : HasFDerivAt F B (finiteBookPolar (fun _↦(1:ℂ)) p))
    (hτ : HasFDerivAt τ A p.2)
    (hSym : ∀v w : C,complexEuclideanSymplecticTensor (B v) (B w)=complexEuclideanSymplecticTensor v w)
    (hEq : ∀y : P,y.2∈S→F (finiteBookPolar (fun _↦(1:ℂ)) y)=finiteBookPolar b (actualBookAngleShear τ y)) :
    ∀v w : P,cornerCanonicalTensor (cornerAngleShear A v) (cornerAngleShear A w)=cornerCanonicalTensor v w := by
  let e : C := fun _ ↦ 1
  have hE : (F ∘ finiteBookPolar e) =ᶠ[𝓝 p] (finiteBookPolar b ∘ actualBookAngleShear τ) := by
    filter_upwards [(hS.preimage continuous_snd).mem_nhds hpS] with y hy
    exact hEq y hy
  have hp' : ∀i,0<(actualBookAngleShear τ p).2 i := hp
  have hA1 : ∀i,‖e i‖=1 := fun _ ↦ norm_one
  have hF1 := hF.comp p (finiteBookPolar_hasFDerivAt e p hp)
  have hF2 := (finiteBookPolar_hasFDerivAt b (actualBookAngleShear τ p) hp').comp p
    (actualBookAngleShear_hasFDerivAt τ p A hτ)
  have hd : B.comp (finiteBookPolarDifferential e p)=
      (finiteBookPolarDifferential b (actualBookAngleShear τ p)).comp (actualBookAngleShearCLM A) :=
    hF1.fderiv.symm.trans (hE.fderiv_eq.trans hF2.fderiv)
  intro v w
  have h := hSym (finiteBookPolarDifferential e p v) (finiteBookPolarDifferential e p w)
  change complexEuclideanSymplecticTensor ((B.comp (finiteBookPolarDifferential e p)) v)
      ((B.comp (finiteBookPolarDifferential e p)) w)=
        complexEuclideanSymplecticTensor (finiteBookPolarDifferential e p v) (finiteBookPolarDifferential e p w) at h
  rw [hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    finiteBookPolar_actual_pullback b _ _ _ hb hp',
    finiteBookPolar_actual_pullback e _ _ _ hA1 hp] at h
  have h' := mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) h
  exact h'
end CannasHarness.Chapter28ActualRegularBookShearTransfer
