import CannasHarness.Chapter28ActualStabilizerBochnerChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerBochnerChart
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable (ψ : SmoothAction D G E M)

def actualOriginalElementFixedSet (g : G) : Set M := {x|ψ.action g x=x}

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualOriginalElementFixedSet_closed (g : G) :
    IsClosed (actualOriginalElementFixedSet ψ g) :=
  isClosed_eq (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).continuous continuous_id

/-- For ONE arbitrary element of the actual compact original
action, the interior of its actual fixed locus is closed.
At a limit point use the real chart of the full original
stabilizer, not a supplied smooth chart for a cyclic closure.
The fixed linear subspace with interior is the whole model. -/
theorem actualOriginalCompactElement_fixedInterior_clopen (g : G) :
    IsClopen (interior (actualOriginalElementFixedSet ψ g)) := by
  refine ⟨isClosed_of_closure_subset ?_,isOpen_interior⟩
  intro p hp
  let Fix := actualOriginalElementFixedSet ψ g
  have hpFix : p∈Fix := closure_minimal interior_subset (actualOriginalElementFixedSet_closed ψ g) hp
  let h : ↥(ψ.stabilizer p) := ⟨g,hpFix⟩
  obtain ⟨c,hpc,_hsub,_h0,_hcF,_hcI,hInv,hEq,_hread,_hD⟩ :=
    exists_actual_original_stabilizer_bochner_chart ψ p
  let A : E→L[ℝ]E := (stabilizerRepresentation ψ p h).toContinuousLinearMap
  let F : Submodule ℝ E := (A.toLinearMap-LinearMap.id).ker
  let W := c.source ∩ interior Fix
  have hW : IsOpen W := c.open_source.inter isOpen_interior
  have hWn : W.Nonempty := (mem_closure_iff_nhds.mp hp) c.source (c.open_source.mem_nhds hpc)
  have hIm : IsOpen (c '' W) :=
    (c.isOpen_image_iff_of_subset_source inter_subset_left).mpr hW
  have hSub : c '' W⊆F := by
    rintro y ⟨x,hx,rfl⟩
    have hxfix₀ : x∈Fix := interior_subset hx.2
    have hxfix : ψ.action h.val x=x := hxfix₀
    have he := hEq h x hx.1
    rw [hxfix] at he
    change A (c x)-c x=0
    exact sub_eq_zero.mpr he.symm
  have hTop : F=⊤ := F.eq_top_of_nonempty_interior'
    ((hWn.image c).mono (interior_maximal hSub hIm))
  have hCF : c.source⊆Fix := by
    intro x hx
    have hS : c x∈F := hTop.symm ▸ Submodule.mem_top
    have hA : A (c x)=c x := by
      change A (c x)-c x=0 at hS
      exact sub_eq_zero.mp hS
    change ψ.action h.val x=x
    apply c.injOn ((hInv h x).mpr hx) hx
    exact (hEq h x hx).trans hA
  exact interior_maximal hCF c.open_source hpc

/-- A genuine fixed native identity derivative yields a whole
open fixed germ. No order hypothesis on the original element. -/
theorem actualOriginalCompactElement_nativeJet_fixedInterior (g : G) (p : M)
    (hp : ψ.action g p=p)
    (hJet : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p=ContinuousLinearMap.id ℝ E) :
    p∈interior (actualOriginalElementFixedSet ψ g) := by
  let h : ↥(ψ.stabilizer p) := ⟨g,hp⟩
  obtain ⟨c,hpc,_hsub,_h0,_hcF,_hcI,hInv,hEq,_hread,_hD⟩ :=
    exists_actual_original_stabilizer_bochner_chart ψ p
  have hSrc : c.source⊆actualOriginalElementFixedSet ψ g := by
    intro x hx
    change ψ.action h.val x=x
    apply c.injOn ((hInv h x).mpr hx) hx
    have he := hEq h x hx
    change c (ψ.action h.val x)=
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p : E→L[ℝ]E) (c x) at he
    rw [hJet] at he
    exact he
  exact interior_maximal hSrc c.open_source hpc

/-- Original connected propagation for the actual compact action,
not a general false uniqueness theorem for smooth maps. -/
theorem actualOriginalCompactElement_nativeJet_global [PreconnectedSpace M]
    (g : G) (p : M) (hp : ψ.action g p=p)
    (hJet : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p=ContinuousLinearMap.id ℝ E) :
    ∀ q : M,ψ.action g q=q := by
  have hP := actualOriginalCompactElement_nativeJet_fixedInterior ψ g p hp hJet
  have hU := (actualOriginalCompactElement_fixedInterior_clopen ψ g).eq_univ ⟨p,hP⟩
  intro q
  have hq : q∈interior (actualOriginalElementFixedSet ψ g) := hU.symm ▸ mem_univ q
  have hf : q∈actualOriginalElementFixedSet ψ g := interior_subset hq
  exact hf

end CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior
