import CannasHarness.Chapter17ActualKodairaThurstonCoverHomotopyLift

/-! The actual path-lift endpoint is a complete invariant of a literal
fixed-endpoint homotopy square. For the converse, use the straight-line
homotopy in the original real covering and project it. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Function Topology
open scoped unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

/-- The actual continuous-square fixed-endpoint relation. No equivalence
with a separately bundled fundamental-group type is asserted here. -/
def KTFixedEndpointHomotopy (p q : I → ActualKTQuotient) (a b : ActualKTQuotient) : Prop :=
  ∃ H : I×I → ActualKTQuotient, Continuous H ∧
    (∀ t, H (0,t) = p t) ∧ (∀ t, H (1,t) = q t) ∧
    (∀ s, H (s,0) = a) ∧ ∀ s, H (s,1) = b

def ktAffineLiftSquare (f g : I → Phase) (v : I×I) : Phase :=
  (1-(v.1 : ℝ)) • f v.2 + (v.1 : ℝ) • g v.2

theorem ktAffineLiftSquare_continuous (f g : I → Phase) (hf : Continuous f) (hg : Continuous g) :
    Continuous (ktAffineLiftSquare f g) := by
  have hclock : Continuous (fun v : I×I => (v.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub hclock).smul (hf.comp continuous_snd)).add
    (hclock.smul (hg.comp continuous_snd))

theorem ktAffineLiftSquare_zero (f g : I → Phase) (t : I) : ktAffineLiftSquare f g (0,t) = f t := by
  change (1-(0:ℝ)) • f t + (0:ℝ) • g t = f t
  simp

theorem ktAffineLiftSquare_one (f g : I → Phase) (t : I) : ktAffineLiftSquare f g (1,t) = g t := by
  change (1-(1:ℝ)) • f t + (1:ℝ) • g t = g t
  simp

theorem ktAffineLiftSquare_eq_at (f g : I → Phase) (s t : I) (h : f t = g t) :
    ktAffineLiftSquare f g (s,t) = f t := by
  change (1-(s:ℝ)) • f t + (s:ℝ) • g t = f t
  rw [← h,← add_smul,sub_add_cancel,one_smul]

/-- Equal starting lifts are homotopic relative to the actual endpoints
downstairs if and only if their lifted endpoints agree upstairs. -/
theorem ktActualFixedEndpointHomotopy_iff (p q : I → ActualKTQuotient)
    (f g : I → Phase) (hf : Continuous f) (hg : Continuous g)
    (hfp : ∀ t, ktProjection (f t) = p t) (hgp : ∀ t, ktProjection (g t) = q t)
    (h₀ : f 0 = g 0) :
    KTFixedEndpointHomotopy p q (ktProjection (f 0)) (ktProjection (f 1)) ↔ f 1 = g 1 := by
  constructor
  · rintro ⟨H,hH,hH₀,hH₁,hStart,hEnd⟩
    exact ktActualPathLift_endpoints_of_fixed_homotopy H hH (f 0)
      (fun s => (hStart s).symm) (ktProjection (f 1)) hEnd f g hf hg rfl h₀.symm
      (fun t => (hfp t).trans (hH₀ t).symm) (fun t => (hgp t).trans (hH₁ t).symm)
  · intro h₁
    refine ⟨ktProjection ∘ ktAffineLiftSquare f g,
      ktProjection_isOpenQuotientMap.continuous.comp (ktAffineLiftSquare_continuous f g hf hg),
      ?_,?_,?_,?_⟩
    · intro t
      exact (congrArg ktProjection (ktAffineLiftSquare_zero f g t)).trans (hfp t)
    · intro t
      exact (congrArg ktProjection (ktAffineLiftSquare_one f g t)).trans (hgp t)
    · intro s
      exact congrArg ktProjection (ktAffineLiftSquare_eq_at f g s 0 h₀)
    · intro s
      exact congrArg ktProjection (ktAffineLiftSquare_eq_at f g s 1 h₁)

/-- Each original deck element is the endpoint displacement of an actual
native based loop, realized by projecting the real affine arc upstairs. -/
theorem ktEveryGamma_is_actual_based_path_endpoint (x : Phase) (γ : PrintedGamma) :
    ∃ p : Path (ktProjection x) (ktProjection x),
      ∃ F : Path x (γ • x), ∀ r : I, ktProjection (F r) = p r := by
  let f : I → Phase := fun _ => x
  let g : I → Phase := fun _ => γ • x
  let a := fun r : I => ktAffineLiftSquare f g (r,0)
  have ha : Continuous a := (ktAffineLiftSquare_continuous f g continuous_const continuous_const).comp
    (continuous_id.prodMk continuous_const)
  have ha₀ : a 0 = x := ktAffineLiftSquare_zero f g 0
  have ha₁ : a 1 = γ • x := ktAffineLiftSquare_one f g 0
  let F : Path x (γ • x) := ⟨⟨a,ha⟩,ha₀,ha₁⟩
  let p : Path (ktProjection x) (ktProjection x) :=
    ⟨⟨ktProjection ∘ a,ktProjection_isOpenQuotientMap.continuous.comp ha⟩,
      congrArg ktProjection ha₀,(congrArg ktProjection ha₁).trans (ktProjection_smul γ x)⟩
  exact ⟨p,F,fun _ => rfl⟩

#print axioms ktAffineLiftSquare_continuous
#print axioms ktActualFixedEndpointHomotopy_iff
#print axioms ktEveryGamma_is_actual_based_path_endpoint

end CannasHarness.Ch17ActualKodairaThurston
