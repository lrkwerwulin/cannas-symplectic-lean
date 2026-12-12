import CannasHarness.Chapter06ActualGlobalTwoTimeFlow
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I2" => ModelWithCorners.prod IR (ModelWithCorners.prod IR IE)
structure ActualLocalTimeFlow (V : ActualTimeField E M) (I : Set ℝ) (U : Set M) where
  eval : ℝ→ℝ→M→M
  jointly : ContMDiffOn I2 IE ∞ (fun z : ℝ×ℝ×M => eval z.1 z.2.1 z.2.2) (I×ˢ(I×ˢU))
  diagonal : ∀ s∈I, ∀ x∈U, eval s s x=x
  derivative : ∀ s∈I, ∀ x∈U, ActualTimeSolutionOn V I (fun t => eval t s x)
  local_diffeo : ∀ t∈I, ∀ s∈I, ∃ e : M ≃ₘ⟮IE,IE⟯ M,
    IsOpen (e '' U) ∧ (∀ x, e x=eval t s x) ∧ (∀ x, e.symm x=eval s t x)
  unique : ∀ a b : ℝ, Ioo a b⊆I → ∀ s∈Ioo a b, ∀ x∈U, ∀ γ : ℝ→M,
    ActualTimeSolutionOn V (Ioo a b) γ → γ s=x → ∀ t∈Ioo a b, γ t=eval t s x
theorem exists_actual_local_two_time_flow (V : ActualTimeField E M) (hV : SmoothTimeField V)
    (τ : ℝ) (p : M) :
    ∃ a b : ℝ, ∃ U : Set M, τ∈Ioo a b ∧ IsOpen U ∧ p∈U ∧
      Nonempty (ActualLocalTimeFlow V (Ioo a b) U) := by
  let c : SmoothBumpFunction IE p := Classical.choice inferInstance
  let V' : ActualTimeField E M := fun t x => c x • V t x
  have hV' : SmoothTimeField V' := smoothTimeField_smulSpace V hV c c.contMDiff
  have hK : ActualTimeSupportOnCompactIntervals V' := by
    intro _ _
    refine ⟨tsupport c,c.hasCompactSupport,?_⟩
    intro u _ x hx
    have h : c x=0 := notMem_support.mp (fun h => hx (subset_closure h))
    simp [V',h]
  obtain ⟨P⟩ := exists_actual_global_time_flow V' hV' hK
  let O : Set M := interior {x | c x=1}
  have hpO : p∈O := mem_interior_iff_mem_nhds.mpr c.eventuallyEq_one
  let U₀ : Set (ℝ×ℝ×M) := (fun q : ℝ×ℝ×M => P.eval q.1 q.2.1 q.2.2) ⁻¹' O
  have hU₀ : IsOpen U₀ := P.jointly.continuous.isOpen_preimage _ isOpen_interior
  have hu : (τ,τ,p)∈U₀ := by simpa [U₀,P.diagonal] using hpO
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hU₀.mem_nhds hu)
  obtain ⟨C,hC,D,hD,hCD⟩ := mem_nhds_prod_iff.mp hB
  obtain ⟨a,b,hτ,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hA hC)
  let U := interior D
  have hp : p∈U := mem_interior_iff_mem_nhds.mpr hD
  have hstay (s t : ℝ) (hs : s∈Ioo a b) (ht : t∈Ioo a b) (x : M) (hx : x∈U) :
      P.eval t s x∈O := by
    change (t,s,x)∈U₀
    exact hAB ⟨(hI ht).1,hCD ⟨(hI hs).2,interior_subset hx⟩⟩
  have hsol (s : ℝ) (hs : s∈Ioo a b) (x : M) (hx : x∈U) :
      ActualTimeSolutionOn V (Ioo a b) (fun t => P.eval t s x) := by
    intro t ht
    have heq : c (P.eval t s x)=1 := interior_subset (s:={y : M | c y=1}) (hstay s t hs ht x hx)
    simpa only [V',heq,one_smul] using P.derivative s x t (mem_univ t)
  refine ⟨a,b,U,hτ,isOpen_interior,hp,⟨⟨P.eval,P.jointly.contMDiffOn,
    (fun s _ x _ => P.diagonal s x),hsol,?_,?_⟩⟩⟩
  · intro t _ s _
    let e := P.diffeo hV' t s
    exact ⟨e,e.toHomeomorph.isOpenMap U isOpen_interior,
      P.diffeo_apply hV' t s,P.diffeo_symm_apply hV' t s⟩
  · intro l u hI' s hs x hx γ hγ hz t ht
    exact native_time_solution_unique V hV hs _ _ hγ
      (fun r hr => hsol s (hI' hs) x hx r (hI' hr))
      (hz.trans (P.diagonal s x).symm) ht
#print axioms exists_actual_local_two_time_flow
end CannasHarness.Smooth.Ch06ActualTimeFlow
