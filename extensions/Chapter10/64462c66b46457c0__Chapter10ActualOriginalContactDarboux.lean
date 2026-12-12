import CannasHarness.Chapter10ActualModelContactDarboux

/-! Cannas da Silva, Theorem 10.4 (original PDF p.67, printed
p.59, item b004). Actual centered local coordinates on the original
manifold, with both smooth directions and original hyperplanes equal
to the kernel of dz+∑xᵢdyᵢ. No choice of coorientation, contact form,
Reeb field, flowbox, or model Darboux map is part of the assumptions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 56000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch10ActualOriginalContactDarboux
open Ch10ActualOriginalContactReebChart Ch10ActualContactReebFlow Ch10ActualContactReebFlowbox
open Ch10ActualModelContactDarboux
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (DarbouxModel n×ℝ) M]
variable [IsManifold 𝓘(ℝ,DarbouxModel n×ℝ) ∞ M]
local notation "E" => (DarbouxModel n×ℝ)
local notation "J" => 𝓘(ℝ,DarbouxModel n×ℝ)

/-- A true centered open map from the model into the original M,
carrying the original locally defining Pfaff form literally, not
just its kernel or its value at the centre. -/
theorem exists_original_manifold_strict_contact_coordinates (H : ContactStructure E M) (p : M) :
    ∃ (U : Set M) (α : Form E M 1) (a : OpenPartialHomeomorph E M),
      IsDefiningFormOn H.hyperplanes α U ∧ a.target⊆U ∧
      0∈a.source ∧ a 0=p ∧ ContMDiffOn J J ∞ a a.source ∧
      ContMDiffOn J J ∞ a.symm a.target ∧
      ∀ x∈a.source,∀v : E,
        Form.eval₁ α (a x) (mfderiv J J a x v)=v.2+∑ i : Fin n,x.1.1 i*v.1.2 i := by
  obtain ⟨A⟩ := exists_actual_original_contact_reeb_chart H p
  obtain ⟨P⟩ := exists_actual_contact_reeb_flow_germ A
  obtain ⟨Q⟩ := exists_actual_original_reeb_flowbox P
  obtain ⟨e,he₀,he0,heT,heF,heI,hePull⟩ := exists_actual_model_contact_darboux Q
  let c := chartAt E p
  let a := e.trans c.symm
  have haS : a.source=e.source∩e ⁻¹' c.target := OpenPartialHomeomorph.trans_source e c.symm
  have haT : a.target=c.source∩c ⁻¹' e.target := OpenPartialHomeomorph.trans_target e c.symm
  have hSrc : (0:E)∈a.source := haS.symm ▸
    ⟨he₀, (A.model_in_domain (heT (e.map_source he₀))).1⟩
  have ha₀ : a 0=p := by
    change c.symm (e 0)=p
    rw [he0]
    exact c.left_inv (mem_chart_source E p)
  have hU : a.target⊆A.manifoldDomain := by
    intro x hx
    have h := haT ▸ hx
    have hx' := (A.model_in_domain (heT h.2)).2
    change c.symm (c x)∈A.manifoldDomain at hx'
    rwa [c.left_inv h.1] at hx'
  have hc : ContMDiffOn J J ∞ c c.source := contMDiffOn_chart
  have hcI : ContMDiffOn J J ∞ c.symm c.target := contMDiffOn_chart_symm
  have haF : ContMDiffOn J J ∞ a a.source := by
    rw [OpenPartialHomeomorph.coe_trans,haS]
    exact hcI.comp (heF.contMDiffOn.mono inter_subset_left) (fun _ h=>h.2)
  have haI : ContMDiffOn J J ∞ a.symm a.target := by
    rw [OpenPartialHomeomorph.coe_trans_symm,haT]
    exact heI.contMDiffOn.comp (hc.mono inter_subset_left) (fun _ h=>h.2)
  refine ⟨A.manifoldDomain,A.definingForm,a,A.defining,hU,hSrc,ha₀,haF,haI,?_⟩
  intro x hx v
  have hx' := haS ▸ hx
  have hF := (heF.contDiffAt (e.open_source.mem_nhds hx'.1)).differentiableAt (by simp)
  have hC := (hcI.contMDiffAt (c.open_target.mem_nhds hx'.2)).mdifferentiableAt (by simp)
  have hD := (hC.hasMFDerivAt.comp x hF.hasFDerivAt.hasMFDerivAt).mfderiv
  change mfderiv J J a x=(mfderiv J J c.symm (e x)).comp (fderiv ℝ e x) at hD
  rw [hD]
  have h := hePull x hx'.1 v
  change A.definingForm (a x)
    (fun i : Fin 1=>mfderiv J J c.symm (e x) (![fderiv ℝ e x v] i))=_ at h
  have hi : (fun i : Fin 1=>mfderiv J J c.symm (e x) (![fderiv ℝ e x v] i))=
      ![mfderiv J J c.symm (e x) (fderiv ℝ e x v)] := by
    funext i
    fin_cases i
    rfl
  rw [hi] at h
  exact h

/-- Original numbered Cannas Theorem 10.4. -/
theorem actual_cannas_contact_darboux (H : ContactStructure E M) : contactDarbouxStatement H := by
  intro p
  obtain ⟨U,α,a,hDef,hDomain,h₀,hP,hF,hI,hPf⟩ :=
    exists_original_manifold_strict_contact_coordinates H p
  have hp : p∈a.target := hP ▸ a.map_source h₀
  have hAp : a.symm p=0 := hP ▸ a.left_inv h₀
  refine ⟨a.symm,hp,hAp,hI,hF,?_⟩
  intro x hx v
  let z := a.symm x
  let w := mfderiv J J a.symm x v
  have hz : z∈a.source := a.map_target hx
  have hzx : a z=x := a.right_inv hx
  have hA := (hF.contMDiffAt (a.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hB := (hI.contMDiffAt (a.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hEq : ((a : E→M) ∘ (a.symm : M→E))=ᶠ[𝓝 x] (id : M→M) := by
    filter_upwards [a.open_target.mem_nhds hx] with y hy
    exact a.right_inv hy
  have hD : mfderiv J J ((a : E→M) ∘ (a.symm : M→E)) x=ContinuousLinearMap.id ℝ E :=
    hEq.mfderiv_eq.trans (mfderiv_id (I:=J))
  have hComp : mfderiv J J ((a : E→M) ∘ (a.symm : M→E)) x =
      (mfderiv J J a z).comp (mfderiv J J a.symm x) := mfderiv_comp x hA hB
  have hv : mfderiv J J a z w=v :=
    congrArg (fun L : E→L[ℝ]E=>L v) (hComp.symm.trans hD)
  have h := hPf z hz w
  change Form.eval₁ α (a z) (mfderiv J J a z w)=_ at h
  rw [hv,hzx] at h
  change v∈H.hyperplanes x ↔ w.2+∑ i : Fin n,z.1.1 i*w.1.2 i=0
  rw [←h]
  exact (hDef.2 x (hDomain hx)).2 v

#print axioms exists_original_manifold_strict_contact_coordinates
#print axioms actual_cannas_contact_darboux
end CannasHarness.Smooth.Ch10ActualOriginalContactDarboux

