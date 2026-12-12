import CannasHarness.Chapter11HoferNativeBubbleEnergyLiminf
import CannasHarness.Chapter11HoferNativeBubbleCRClosure
import CannasHarness.Chapter11HoferNativeWholePlaneLogPolarMap

/-! The compactness-transfer step for a genuine normalized
affine blow-up: an independently obtained smooth first-jet limit
is nonconstant, satisfies actual native cylindrical CR, and
retains the original cutoff energy budget. No extraction or
Bishop-family existence premise is hidden. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

/-- Compactness transfer, not a compactness theorem. The actual
parallel first jets and the smooth limit are given by a separate
analytic construction. All CR, nonconstancy and energy conclusions
are derived, not assumed for the limit. -/
theorem actual_native_normalized_affine_bubble_whole_plane
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (U : ℕ→Set P) (hU : ∀ n,IsOpen (U n))
    (b : ℕ→P) (r shift : ℕ→ℝ) (hr : ∀ n,0<r n)
    (hEx : ∀ z : P,∀ᶠ n : ℕ in atTop,nativeBubbleAffine (b n) (r n) z∈U n)
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (huₙ : ∀ n,ContMDiffOn IP IE ∞ (uₙ n) (U n)) (haₙ : ∀ n,ContDiffOn ℝ ∞ (aₙ n) (U n))
    (hCRₙ : ∀ n z, z∈U n→CylindricalCRAt α R (J (uₙ n z)) (uₙ n) (aₙ n) z)
    (hu : ContMDiff IP IE ∞ u) (ha : ContDiff ℝ ∞ a)
    (hJets : NativeBubbleFirstJets (E:=E) (fun n=>nativeBubbleProjection (uₙ n) (b n) (r n))
      (fun n=>nativeBubbleHeight (aₙ n) (b n) (r n) (shift n)) u a)
    (z v : P) (speed : TB→ℝ) (hSpeed : Continuous speed)
    (hZero : ∀ p : M,speed (⟨p,0⟩ : TB)=0)
    (hNorm : Tendsto (fun n=>
      ‖fderiv ℝ (nativeBubbleHeight (aₙ n) (b n) (r n) (shift n)) z v‖+
      speed (nativeBubbleDirection (nativeBubbleProjection (uₙ n) (b n) (r n)) z v)) atTop (𝓝 1))
    (K : ℝ≥0∞) (hK : K<(∞:ℝ≥0∞))
    (hBudget : ∀ n,actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n)≤K) :
    ∃ F : NativeWholePlaneCRMap α R (fun p w=>J p w),
      F.u=u ∧ F.a=a ∧
      (∃ x y : P,(F.a x,F.u x)≠(F.a y,F.u y)) ∧
      actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)≤K ∧
      actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)<(∞:ℝ≥0∞) := by
  let u' : ℕ→P→M := fun n=>nativeBubbleProjection (uₙ n) (b n) (r n)
  let a' : ℕ→P→ℝ := fun n=>nativeBubbleHeight (aₙ n) (b n) (r n) (shift n)
  have hC (w : P) : ∀ᶠ n : ℕ in atTop,CylindricalCRAt α R (J (u' n w)) (u' n) (a' n) w :=
    (hEx w).mono (fun n hn=>native_bubble_actual_CR_invariance α R J (uₙ n) (aₙ n)
      (hU n) (huₙ n) (haₙ n) (b n) (r n) (shift n) w hn (hCRₙ n _ hn))
  let F : NativeWholePlaneCRMap α R (fun p w=>J p w) :=
    ⟨u,a,hu,ha,actual_native_bubble_CR_closed α hα R J hJC hJets hC⟩
  have hE : actualOpenDomainHoferEnergy α u a (univ:Set P)≤K := by
    refine (actual_native_affine_bubble_energy_liminf α hα U hU b r shift hr hEx huₙ haₙ hu ha hJets).trans ?_
    exact (liminf_le_liminf (v:=fun _ : ℕ=>K) (Eventually.of_forall hBudget)).trans_eq (liminf_const K)
  exact ⟨F,rfl,rfl,native_bubble_normalized_jet_nonconstant hJets z v speed hSpeed hZero hNorm,hE,hE.trans_lt hK⟩

#print axioms actual_native_normalized_affine_bubble_whole_plane
end CannasHarness.Smooth.Ch11HoferNativeBubble
