import CannasHarness.Chapter11HoferNativeBishopActualCRLinearization

/-! The derivative factorization at the fixed actual centre.
The coefficient in both factors is a constant operator. Nothing
here identifies it with a standard orthogonal matrix. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopFrozenCR (J₀ : F→L[ℝ]F) (f : P→F) (z : P) : F :=
  nativeBishopCRJet f domainT z-J₀ (nativeBishopCRJet f domainS z)

def nativeBishopInteriorLaplacian (f : P→F) (z : P) : F :=
  fderiv ℝ (fderiv ℝ f) z domainT domainT+
    fderiv ℝ (fderiv ℝ f) z domainS domainS

theorem native_bishop_frozen_CR_partial (J₀ : F→L[ℝ]F) (f : P→F) (e z : P)
    (hf : ContDiffAt ℝ ∞ f z) :
    fderiv ℝ (nativeBishopFrozenCR J₀ f) z e =
      fderiv ℝ (fderiv ℝ f) z e domainT-J₀ (fderiv ℝ (fderiv ℝ f) z e domainS) := by
  have hS := native_bishop_actual_CR_jet_derivative hf domainS
  have hT := native_bishop_actual_CR_jet_derivative hf domainT
  have hD := hT.sub (J₀.hasFDerivAt.comp z hS)
  change HasFDerivAt (nativeBishopFrozenCR J₀ f) _ z at hD
  rw [hD.fderiv]
  rfl

theorem native_bishop_actual_frozen_CR_factorization
    (J₀ : F→L[ℝ]F) (hJ : ∀ v,J₀ (J₀ v)=-v) (f : P→F) (z : P)
    (hf : ContDiffAt ℝ ∞ f z) :
    nativeBishopFrozenCR (-J₀) (nativeBishopFrozenCR J₀ f) z =
      nativeBishopInteriorLaplacian f z := by
  change fderiv ℝ (nativeBishopFrozenCR J₀ f) z domainT -
    (-J₀) (fderiv ℝ (nativeBishopFrozenCR J₀ f) z domainS) = _
  rw [neg_apply,sub_neg_eq_add,native_bishop_frozen_CR_partial J₀ f domainT z hf,
    native_bishop_frozen_CR_partial J₀ f domainS z hf,map_sub,hJ]
  have hSym : IsSymmSndFDerivAt ℝ f z := hf.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  rw [hSym.eq domainS domainT]
  unfold nativeBishopInteriorLaplacian
  abel

theorem native_bishop_actual_frozen_CR_reverse_factorization
    (J₀ : F→L[ℝ]F) (hJ : ∀ v,J₀ (J₀ v)=-v) (f : P→F) (z : P)
    (hf : ContDiffAt ℝ ∞ f z) :
    nativeBishopFrozenCR J₀ (nativeBishopFrozenCR (-J₀) f) z =
      nativeBishopInteriorLaplacian f z := by
  have hNeg (v : F) : (-J₀) ((-J₀) v)=-v := by
    simp only [neg_apply,map_neg,neg_neg,hJ]
  simpa only [neg_neg] using native_bishop_actual_frozen_CR_factorization (-J₀) hNeg f z hf

#print axioms native_bishop_actual_frozen_CR_factorization
#print axioms native_bishop_actual_frozen_CR_reverse_factorization
end CannasHarness.Smooth.Ch11HoferNativeBubble
