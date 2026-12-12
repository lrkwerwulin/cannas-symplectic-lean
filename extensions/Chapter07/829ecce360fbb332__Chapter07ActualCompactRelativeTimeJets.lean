import CannasHarness.Chapter07ActualRelativeTimeDerivative

/-! Actual iterated endpoint time jets of a relative compactly spatial
supported family. Every order is genuinely C∞ in space and all jet
supports lie in one original compact set, a usable input for a Borel
extension rather than a naked assumed formal jet. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace CannasHarness.Chapter07ActualCompactRelativeTimeJets
open Chapter07ActualRelativeTimeDerivative
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def actualRelativeTimeJet (s : Set ℝ) (L : ℝ×E→V) : ℕ→ℝ×E→V
  | 0=>L
  | n+1=>fun z=>derivWithin (fun a=>actualRelativeTimeJet s L n (a,z.2)) s z.1

theorem actualRelativeTimeJet_smooth {s : Set ℝ} {W : Set E}
    (hs : UniqueDiffOn ℝ s) (hW : IsOpen W) {L : ℝ×E→V} (hL : ContDiffOn ℝ ∞ L (s×ˢW))
    (n : ℕ) : ContDiffOn ℝ ∞ (actualRelativeTimeJet s L n) (s×ˢW) := by
  induction n with
  | zero => exact hL
  | succ n ih => exact derivWithin_timeSlice_smooth hs hW ih

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem actualRelativeTimeJet_zero_off_carrier {s : Set ℝ} {C : Set E}
    {L : ℝ×E→V} (hL : ∀ t∈s,∀ x∉C,L (t,x)=0)
    (n : ℕ) {t : ℝ} (ht : t∈s) {x : E} (hx : x∉C) :
    actualRelativeTimeJet s L n (t,x)=0 := by
  induction n generalizing t with
  | zero => exact hL t ht x hx
  | succ n ih =>
    change derivWithin (fun a=>actualRelativeTimeJet s L n (a,x)) s t=0
    have hEq : EqOn (fun a=>actualRelativeTimeJet s L n (a,x)) (fun _ : ℝ=>(0:V)) s :=
      fun u hu=>ih hu
    rw [derivWithin_congr hEq (hEq ht),derivWithin_fun_const,Pi.zero_apply]

/-- At any original time, in particular each endpoint of [0,1], every
true time-jet coefficient is globally smooth in the original spatial
model and has compact support contained in that same fixed compact set. -/
theorem actualRelativeTimeJet_spatial_smooth_compact {s : Set ℝ} {C : Set E}
    (hs : UniqueDiffOn ℝ s) (hC : IsCompact C) {L : ℝ×E→V}
    (hL : ContDiffOn ℝ ∞ L (s×ˢuniv)) (hZ : ∀ t∈s,∀ x∉C,L (t,x)=0)
    (n : ℕ) {t : ℝ} (ht : t∈s) :
    ContDiff ℝ ∞ (fun x=>actualRelativeTimeJet s L n (t,x)) ∧
      HasCompactSupport (fun x=>actualRelativeTimeJet s L n (t,x)) ∧
      tsupport (fun x=>actualRelativeTimeJet s L n (t,x))⊆C := by
  let f : E→V := fun x=>actualRelativeTimeJet s L n (t,x)
  have hf : ContDiff ℝ ∞ f := by
    apply contDiffOn_univ.mp
    have hEmb : ContDiff ℝ ∞ (fun x : E=>(t,x)) := contDiff_const.prodMk contDiff_id
    exact (actualRelativeTimeJet_smooth hs isOpen_univ hL n).comp hEmb.contDiffOn
      (fun _ h=>⟨ht,h⟩)
  have hSupport : f.support⊆C := by
    intro y hy
    by_contra hno
    exact hy (actualRelativeTimeJet_zero_off_carrier hZ n ht hno)
  have hSupp : tsupport f⊆C := closure_minimal hSupport hC.isClosed
  exact ⟨hf,hC.of_isClosed_subset isClosed_closure hSupp,hSupp⟩

#print axioms actualRelativeTimeJet_smooth
#print axioms actualRelativeTimeJet_zero_off_carrier
#print axioms actualRelativeTimeJet_spatial_smooth_compact
end CannasHarness.Chapter07ActualCompactRelativeTimeJets
