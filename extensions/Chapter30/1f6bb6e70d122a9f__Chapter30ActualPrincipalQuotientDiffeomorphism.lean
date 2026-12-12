import CannasHarness.CodexAIGCUnnumbered25BasicDescent

/-! Genuine native smooth descent of equivariant diffeomorphisms
between actual principal bundle presentations. Both descended maps
are constructed using explicit sections of the existing bundles. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

section Quotient

variable {D G E F P B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
  [TopologicalSpace B] [ChartedSpace F B]
  {φ : SmoothAction D G E P} {π : P→B}
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold IE ∞ P] in
/-- A true local smooth section provides the actual differential
right inverse at any point of its domain. -/
theorem actual_principal_smooth_section_derivative
    (h : IsPrincipalBundle (F:=F) φ π)
    {U : Set B} {s : B→P} (hU : IsOpen U) (hs : ContMDiffOn IF IE ∞ s U)
    (hr : ∀ b∈U, π (s b)=b) {b : B} (hb : b∈U) :
    (show E→L[ℝ] F from mfderiv IE IF π (s b)).comp
      (show F→L[ℝ] E from mfderiv IF IE s b)=ContinuousLinearMap.id ℝ F := by
  have he : (π ∘ s) =ᶠ[𝓝 b] id := eventuallyEq_of_mem (hU.mem_nhds hb) hr
  calc
    _=(show F→L[ℝ] F from mfderiv IF IF (π ∘ s) b) :=
      (mfderiv_comp b (h.projection_smooth.mdifferentiableAt (by simp))
        (((hs b hb).contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt (by simp))).symm
    _=_ := (he.mfderiv_eq (I:=IF) (I':=IF)).trans mfderiv_id

/-- The actual projection is surjective, even for the empty base
and without choosing a default point in the total space. -/
theorem actual_principal_projection_surjective
    (h : IsPrincipalBundle (F:=F) φ π) : Surjective π := by
  intro b
  obtain ⟨U,s,_,hb,_,hr⟩ := h.exists_localSmoothSection b
  exact ⟨s b,hr b hb⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold IE ∞ P] in
theorem actual_principal_projection_action
    (h : IsPrincipalBundle (F:=F) φ π) (g : G) (p : P) :
    π (φ.action g p)=π p := by
  have hx : φ.action g p ∈ φ.orbit p := ⟨g,rfl⟩
  rw [← h.fibers p] at hx
  exact hx

/-- Actual smoothness of a descended map follows from the original
smooth composite using a genuine local smooth section. -/
theorem actual_principal_smooth_of_smooth_composite
    {W Q : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Q] [ChartedSpace W Q]
    (h : IsPrincipalBundle (F:=F) φ π) (f : B→Q)
    (hf : ContMDiff IE 𝓘(ℝ,W) ∞ (f ∘ π)) : ContMDiff IF 𝓘(ℝ,W) ∞ f := by
  intro q
  obtain ⟨U,s,hU,hq,hs,hr⟩ := h.exists_localSmoothSection q
  have hc : ContMDiffAt IF 𝓘(ℝ,W) ∞ ((f ∘ π) ∘ s) q :=
    hf.contMDiffAt.comp q ((hs q hq).contMDiffAt (hU.mem_nhds hq))
  apply hc.congr_of_eventuallyEq
  exact eventuallyEq_of_mem (hU.mem_nhds hq) (fun q hq => by change f q=f (π (s q)); rw [hr q hq])

variable {H K X Y : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold 𝓘(ℝ,H) ∞ X]
  [TopologicalSpace Y] [ChartedSpace K Y]
  {ψ : SmoothAction D G H X} {q : X→Y}
local notation "IH" => 𝓘(ℝ,H)
local notation "IK" => 𝓘(ℝ,K)

/-- An actual equivariant diffeomorphism of the total spaces
induces an actual diffeomorphism of the base manifolds in the
given native principal-bundle presentations, with both exact
projection diagrams. No topology or smoothness is transported
onto a different quotient presentation. -/
theorem actual_native_principal_quotient_diffeomorphism
    (hπ : IsPrincipalBundle (F:=F) φ π) (hq : IsPrincipalBundle (F:=K) ψ q)
    (e : Diffeomorph IE IH P X ∞)
    (he : ∀ g p, e (φ.action g p)=ψ.action g (e p)) :
    ∃ f : Diffeomorph IF IK B Y ∞,
      (∀ p, f (π p)=q (e p)) ∧ (∀ x, f.symm (q x)=π (e.symm x)) := by
  let s : B→P := fun b => (actual_principal_projection_surjective hπ b).choose
  let r : Y→X := fun y => (actual_principal_projection_surjective hq y).choose
  have hs (b : B) : π (s b)=b := (actual_principal_projection_surjective hπ b).choose_spec
  have hr (y : Y) : q (r y)=y := (actual_principal_projection_surjective hq y).choose_spec
  let f : B→Y := fun b => q (e (s b))
  let i : Y→B := fun y => π (e.symm (r y))
  have he' (g : G) (x : X) : e.symm (ψ.action g x)=φ.action g (e.symm x) := by
    apply e.injective
    change e (e.symm (ψ.action g x))=e (φ.action g (e.symm x))
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  have hf (p : P) : f (π p)=q (e p) := by
    have hmem : s (π p)∈φ.orbit p := by
      rw [← hπ.fibers p]
      exact hs (π p)
    obtain ⟨g,hg⟩ := hmem
    change φ.action g p=s (π p) at hg
    change q (e (s (π p)))=q (e p)
    rw [←hg,he,actual_principal_projection_action hq]
  have hi (x : X) : i (q x)=π (e.symm x) := by
    have hmem : r (q x)∈ψ.orbit x := by
      rw [← hq.fibers x]
      exact hr (q x)
    obtain ⟨g,hg⟩ := hmem
    change ψ.action g x=r (q x) at hg
    change π (e.symm (r (q x)))=π (e.symm x)
    rw [←hg,he',actual_principal_projection_action hπ]
  have hF : ContMDiff IF IK ∞ f := by
    apply actual_principal_smooth_of_smooth_composite hπ
    rw [show f ∘ π=q ∘ e from funext hf]
    exact hq.projection_smooth.comp e.contMDiff
  have hI : ContMDiff IK IF ∞ i := by
    apply actual_principal_smooth_of_smooth_composite hq
    rw [show i ∘ q=π ∘ e.symm from funext hi]
    exact hπ.projection_smooth.comp e.symm.contMDiff
  have hIF (b : B) : i (f b)=b := by
    change i (q (e (s b)))=b
    rw [hi,e.symm_apply_apply,hs]
  have hFI (y : Y) : f (i y)=y := by
    change f (π (e.symm (r y)))=y
    rw [hf,e.apply_symm_apply,hr]
  exact ⟨⟨⟨f,i,hIF,hFI⟩,hF,hI⟩,hf,hi⟩

end Quotient

#print axioms actual_principal_smooth_section_derivative
#print axioms actual_principal_projection_surjective
#print axioms actual_principal_projection_action
#print axioms actual_principal_smooth_of_smooth_composite
#print axioms actual_native_principal_quotient_diffeomorphism

end CannasHarness.Smooth.Ch30ActualCircleCoupling
