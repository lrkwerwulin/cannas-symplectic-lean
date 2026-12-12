import CannasHarness.Chapter11HoferNativeCRSameWeakJetMollifiedMixed

/-! From the genuine coordinate inequalities to a joint square-root
modulus. A family shares this modulus only under explicit common
windows and uniform energies of its actual weak jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_jet_budget_monotone (γ E E' M M' : ℝ) (hγ : 0<γ)
    (hE : E≤E') (hM : M≤M') :
    nativeHoferCRJetEnergyBudget γ E M≤nativeHoferCRJetEnergyBudget γ E' M' :=
  add_le_add (mul_le_mul_of_nonneg_left hE (by positivity)) (mul_le_mul_of_nonneg_left hM (by positivity))

theorem NativeHoferCRJetCoordinateModulus.mono {p : P} {γ : ℝ} {q : P→W} {Ks Kt Ls Lt : ℝ}
    (h : NativeHoferCRJetCoordinateModulus p γ q Ks Kt) (hs : Ks≤Ls) (ht : Kt≤Lt) :
    NativeHoferCRJetCoordinateModulus p γ q Ls Lt :=
  ⟨fun s s' t h₁ h₂ h₃=>(h.normal s s' t h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_left hs (abs_nonneg _)),
   fun s t t' h₁ h₂ h₃=>(h.tangent s t t' h₁ h₂ h₃).trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))⟩

theorem native_hofer_CR_closed_rectangle_first_jet_joint_sqrt
    (p : P) (γ : ℝ) (q : P→W) (Ks Kt : ℝ) (hKs : 0≤Ks) (hKt : 0≤Kt)
    (h : NativeHoferCRJetCoordinateModulus p γ q Ks Kt)
    (z w : P) (hz : z∈closedBall p γ) (hw : w∈closedBall p γ) :
    ‖q z-q w‖≤Real.sqrt |z.1-w.1| *Real.sqrt Ks+Real.sqrt |z.2-w.2| *Real.sqrt Kt := by
  rw [←native_hofer_CR_closed_centered_rectangle_eq] at hz hw
  let x : P := (w.1,z.2)
  have hs := h.normal z.1 w.1 z.2 hz.1 hw.1 hz.2
  have ht := h.tangent w.1 z.2 w.2 hw.1 hz.2 hw.2
  have hs' : ‖q z-q x‖≤Real.sqrt |z.1-w.1| *Real.sqrt Ks := by
    rw [←Real.sqrt_mul (abs_nonneg _)]
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg (abs_nonneg _) hKs)).mpr hs
  have ht' : ‖q x-q w‖≤Real.sqrt |z.2-w.2| *Real.sqrt Kt := by
    rw [←Real.sqrt_mul (abs_nonneg _)]
    exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg (abs_nonneg _) hKt)).mpr ht
  calc
    ‖q z-q w‖=‖(q z-q x)+(q x-q w)‖ := by rw [sub_add_sub_cancel]
    _≤‖q z-q x‖+‖q x-q w‖ := norm_add_le _ _
    _≤_ := add_le_add hs' ht'

theorem native_hofer_CR_actual_reflected_family_uniform_jet_coordinate_modulus
    {I : Type*} (v : I→P→W) (p : P) (ε γ : ℝ) (hγ : 0<γ) (hγε : γ<ε)
    (H : I→Fin 2→Fin 2→P→W) (M : I→Fin 2→P→W)
    (E : Fin 2→Fin 2→ℝ) (L : Fin 2→ℝ) :
    let Q := fun (a : I) (i : Fin 2)=>nativeHoferCRWeakFirst (nativeHoferEvenOddExtension (v a)) i
    (∀ a i,ContinuousOn (Q a i) (closedBall p ε))→
    (∀ a i j,MemLp (H a i j) 2 (Measure.restrict ν (ball p ε)))→
    (∀ a i,MemLp (M a i) 2 (Measure.restrict ν (ball p ε)))→
    (∀ (a : I) (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (Q a i) (H a i j) φ (nativeHoferCRWeakAxis j))→
    (∀ (a : I) (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (H a i 0) (M a i) φ domainT)→
    (∀ a i j,nativeHoferCRJetEnergy p γ (H a i j)≤E i j)→
    (∀ a i,nativeHoferCRJetEnergy p γ (M a i)≤L i)→
    ∀ a i,NativeHoferCRJetCoordinateModulus p γ (Q a i)
      (nativeHoferCRJetEnergyBudget γ (E i 0) (L i))
      (nativeHoferCRJetEnergyBudget γ (E i 1) (L i)) := by
  dsimp only
  intro hQ hH hM hW hWM hE hL a i
  have h := native_hofer_CR_true_weak_jet_rectangle_energy_modulus p ε γ hγ hγε
    _ (H a i) (M a i) (hQ a i) (hH a i) (hM a i) (hW a i) (hWM a i)
  exact h.mono
    (native_hofer_CR_jet_budget_monotone γ _ _ _ _ hγ (hE a i 0) (hL a i))
    (native_hofer_CR_jet_budget_monotone γ _ _ _ _ hγ (hE a i 1) (hL a i))

#print axioms native_hofer_CR_closed_rectangle_first_jet_joint_sqrt
#print axioms native_hofer_CR_actual_reflected_family_uniform_jet_coordinate_modulus
end CannasHarness.Smooth.Ch11HoferNativeBoundary
