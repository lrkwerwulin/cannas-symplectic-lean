import CannasHarness.Chapter24ActualCyclicRectangleFactor
import CannasHarness.Chapter24ActualCyclicReconstruction

/-! Cannas §24.2: apply the verified endpoint reconstruction on the
prescribed rectangle to the actual cyclic differential condition.
The integrand is the real partial derivative of the original H at
the fixed real anchor section, not a separately supplied family. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
noncomputable section
open Set Filter Function
open scoped ContDiff Topology

namespace CannasHarness.Chapter24ActualCyclicRectangleReconstruction
open Chapter24ActualDarbouxReductionRows Chapter24ActualCyclicRectangleFactor
  Chapter24ActualCyclicReconstruction Cannas.ActualCoisotropicAffine

variable {n : ℕ}

/-- The literal discarded original Hamiltonian partial at the fixed
real section, along the prescribed retained path. -/
def anchoredDiscardedSpeed (H : Full n → ℝ) (a c : ℝ) (r : ℝ → Reduced n) (t : ℝ) : ℝ :=
  fderiv ℝ H (fixedSlice a c (r t)) (lastMomentum : Full n)

def anchorTimeLift (H : Full n → ℝ) (a c : ℝ) (r : ℝ → Reduced n)
    (t₀ b₀ t : ℝ) : Full n :=
  fixedSlice (reconstructedPosition (anchoredDiscardedSpeed H a c r) t₀ b₀ t) c (r t)

private theorem anchorWindowFactor {O : Set (Reduced n × ℝ)} (hO : IsOpen O)
    {l u a : ℝ} (ha : a ∈ Ioo l u) (H : Full n → ℝ)
    (hH : ContDiffOn ℝ ∞ H (cyclicProductRectangle O l u))
    (hzero : ∀ z ∈ cyclicProductRectangle O l u,
      fderiv ℝ H z (lastPosition : Full n) = 0) :
    CyclicFactorWindow H (anchorHamiltonian H a) (cyclicProductRectangle O l u) O :=
  ⟨cyclicProductRectangle_open hO l u,hO,(fun _ hz => hz.1),
    (anchorHamiltonian_smooth_on_family ha H hH).of_le (by simp),
    anchorHamiltonian_factors_on_rectangle hO ha H hH hzero⟩

private theorem anchoredDrift_agrees {O : Set (Reduced n × ℝ)}
    {l u a : ℝ} (ha : a ∈ Ioo l u) (H : Full n → ℝ)
    (F : CyclicFactorWindow H (anchorHamiltonian H a) (cyclicProductRectangle O l u) O)
    (c : ℝ) (r : ℝ → Reduced n) {t : ℝ} (ht : (r t,c) ∈ O) :
    anchoredDiscardedSpeed H a c r t = actualDiscardedSpeed (anchorHamiltonian H a) c (r t) :=
  actualDiscardedSpeed_is_original_partial H (anchorHamiltonian H a) F (r t) a c ⟨ht,ha⟩

/-- The same primitive has the literal original anchored partial as
integrand at every time in the specified compact convex window. -/
theorem anchoredPrimitive_agrees_with_family
    {J : Set ℝ} (hJ : IsCompact J) (hcv : Convex ℝ J)
    {O : Set (Reduced n × ℝ)} (hO : IsOpen O)
    {l u a : ℝ} (ha : a ∈ Ioo l u) (H : Full n → ℝ)
    (hH : ContDiffOn ℝ ∞ H (cyclicProductRectangle O l u))
    (hzero : ∀ z ∈ cyclicProductRectangle O l u,
      fderiv ℝ H z (lastPosition : Full n) = 0)
    (c : ℝ) (r : ℝ → Reduced n) (hr : ContinuousOn r J)
    (hPath : MapsTo (fun t => (r t,c)) J O) (t₀ b₀ : ℝ) (ht₀ : t₀ ∈ J) :
    EqOn (reconstructedPosition (anchoredDiscardedSpeed H a c r) t₀ b₀)
      (reconstructedPosition (fun t => actualDiscardedSpeed (anchorHamiltonian H a) c (r t)) t₀ b₀) J := by
  let K := anchorHamiltonian H a
  let F := anchorWindowFactor hO ha H hH hzero
  let ν := fun t => actualDiscardedSpeed K c (r t)
  have hν : ContinuousOn ν J := actualDiscardedSpeed_continuousOn K hO F.smoothFamily c r hr hPath
  have he : EqOn (anchoredDiscardedSpeed H a c r) ν J :=
    fun _ ht => anchoredDrift_agrees ha H F c r (hPath ht)
  have heCont : ContinuousOn (anchoredDiscardedSpeed H a c r) J := hν.congr he
  have hNat (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (reconstructedPosition ν t₀ b₀) (anchoredDiscardedSpeed H a c r t) J t :=
    (he ht).symm ▸ reconstructedPosition_hasDerivWithinAt hJ hcv hν t₀ b₀ ht₀ ht
  exact (reconstructedPosition_unique hJ hcv heCont hNat t₀ b₀ ht₀
    (reconstructedPosition_initial ν t₀ b₀)).symm

/-- Under literal vanishing of the last-position partial, the originally
stated signed primitive lifts a prescribed reduced curve to a genuine
Hamiltonian trajectory at all valid times, with no supplied factor or
velocity hypothesis. The factor and the original velocity were derived. -/
theorem anchorTimeLift_actualHamilton
    {J : Set ℝ} (hJ : IsCompact J) (hcv : Convex ℝ J)
    {O : Set (Reduced n × ℝ)} (hO : IsOpen O)
    {l u a : ℝ} (ha : a ∈ Ioo l u) (H : Full n → ℝ)
    (hH : ContDiffOn ℝ ∞ H (cyclicProductRectangle O l u))
    (hzero : ∀ z ∈ cyclicProductRectangle O l u,
      fderiv ℝ H z (lastPosition : Full n) = 0)
    (c : ℝ) (r Y : ℝ → Reduced n) (hr : ∀ t ∈ J, HasDerivWithinAt r (Y t) J t)
    (hPath : MapsTo (fun t => (r t,c)) J O) (t₀ b₀ : ℝ) (ht₀ : t₀ ∈ J)
    (hY : ∀ t ∈ J, ∀ v,
      reducedDarboux (Y t) v = fderiv ℝ (restrictedHamiltonian H a c) (r t) v)
    {t : ℝ} (ht : t ∈ J) (hWindow : anchorTimeLift H a c r t₀ b₀ t ∈ cyclicProductRectangle O l u) :
    let X := reconstructedVelocity (Y t) (anchoredDiscardedSpeed H a c r t)
    HasDerivWithinAt (anchorTimeLift H a c r t₀ b₀) X J t ∧
      ∀ w, fullDarboux X w = fderiv ℝ H (anchorTimeLift H a c r t₀ b₀ t) w := by
  let K := anchorHamiltonian H a
  let F := anchorWindowFactor hO ha H hH hzero
  have hrc : ContinuousOn r J := fun t ht => (hr t ht).continuousWithinAt
  have hEq : EqOn (anchorTimeLift H a c r t₀ b₀) (reconstructedCyclicLift K r c t₀ b₀) J := by
    intro s hs
    exact congrArg (fun d => fixedSlice d c (r s))
      (anchoredPrimitive_agrees_with_family hJ hcv hO ha H hH hzero c r hrc hPath t₀ b₀ ht₀ hs)
  have hWinK : reconstructedCyclicLift K r c t₀ b₀ t ∈ cyclicProductRectangle O l u := by
    rw [← hEq ht]
    exact hWindow
  have hYr : ∀ t ∈ J, ∀ v,
      reducedDarboux (Y t) v = fderiv ℝ (restrictedFamily K c) (r t) v := hY
  obtain ⟨hd,hHam⟩ := reconstructedCyclicLift_actualHamilton hJ hcv H K F
    r Y hr c t₀ b₀ ht₀ hPath hYr ht hWinK
  have hspd := anchoredDrift_agrees ha H F c r (hPath ht)
  dsimp only
  rw [hspd]
  exact ⟨hd.congr_of_mem hEq ht,fun w => (hEq ht).symm ▸ hHam w⟩

#print axioms anchoredPrimitive_agrees_with_family
#print axioms anchorTimeLift_actualHamilton
end CannasHarness.Chapter24ActualCyclicRectangleReconstruction
