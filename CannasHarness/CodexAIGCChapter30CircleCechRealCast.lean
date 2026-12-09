import CannasHarness.CodexAIGCChapter30CircleTotalDegreeTwo

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set
namespace CannasHarness.Smooth.Ch30Chern

variable {E B ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B] [ChartedSpace E B]

theorem intCast_eventually_constant_onOpen {S : Set B}
    (hS : IsOpen S) {g : B → ℤ} (hg : ContinuousOn g S) (x : S) :
    (fun y => (g y : ℝ)) =ᶠ[𝓝 (x : B)] fun _ => (g x : ℝ) := by
  have hgc := (hg x x.property).continuousAt (hS.mem_nhds x.property)
  filter_upwards [hgc.preimage_mem_nhds (isOpen_discrete ({g x} : Set ℤ) |>.mem_nhds (mem_singleton _))] with y hy
  exact congrArg (fun i : ℤ => (i : ℝ)) (mem_singleton_iff.mp hy)

theorem intCast_contMDiffOn {S : Set B}
    (hS : IsOpen S) {g : B → ℤ} (hg : ContinuousOn g S) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => (g y : ℝ)) S := by
  intro x hx
  exact ((intCast_eventually_constant_onOpen hS hg ⟨x,hx⟩).contMDiffAt_iff.mpr
    contMDiffAt_const).contMDiffWithinAt

theorem intCast_scalarDifferentialForm_zero {S : Set B}
    (hS : IsOpen S) {g : B → ℤ} (hg : ContinuousOn g S) (x : S) :
    scalarDifferentialForm (E := E) (fun y => (g y : ℝ)) x = 0 := by
  have hd := (intCast_eventually_constant_onOpen hS hg x).mfderiv_eq
    (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ))
  unfold scalarDifferentialForm
  rw [hd, mfderiv_const]
  rfl

variable {U : ι → Set B} {V : κ → Set B}

theorem IntegerCechTwo.cast_smooth (hU : ∀ i, IsOpen (U i)) (c : IntegerCechTwo U)
    (i j k : ι) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x => (c.coeff i j k x : ℝ)) (triple U i j k) :=
  intCast_contMDiffOn (((hU i).inter (hU j)).inter (hU k)) (c.continuous i j k)

theorem IntegerCechTwo.cast_d_zero (hU : ∀ i, IsOpen (U i)) (c : IntegerCechTwo U)
    (i j k : ι) (x : triple U i j k) :
    scalarDifferentialForm (E := E) (fun y => (c.coeff i j k y : ℝ)) x = 0 :=
  intCast_scalarDifferentialForm_zero (((hU i).inter (hU j)).inter (hU k)) (c.continuous i j k) x

theorem IntegerCechTwo.cast_delta_zero (c : IntegerCechTwo U)
    (i j k l : ι) (x : B) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l) :
    (c.coeff j k l x : ℝ) - (c.coeff i k l x : ℝ) + (c.coeff i j l x : ℝ) -
      (c.coeff i j k x : ℝ) = 0 := by
  exact_mod_cast c.cocycle i j k l x hi hj hk hl

/-- The real image of a fixed-cover integral coboundary relation is a smooth
degree-(1,0) coboundary, with no degree-(1,1) component. -/
theorem FixedCoverCechRelation.cast_smooth_coboundary (hU : ∀ i, IsOpen (U i))
    {c c' : IntegerCechTwo U} (h : FixedCoverCechRelation c c') :
    ∃ b : ι → ι → B → ℝ,
      (∀ i j, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (b i j) (U i ∩ U j)) ∧
      (∀ i j (x : ↥(U i ∩ U j)), scalarDifferentialForm (E := E) (b i j) x = 0) ∧
      (∀ i j k (x : triple U i j k),
        (c.coeff i j k x : ℝ) - (c'.coeff i j k x : ℝ) = b j k x - b i k x + b i j x) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun i j x => (b.coeff i j x : ℝ), ?_, ?_, ?_⟩
  · intro i j
    exact intCast_contMDiffOn ((hU i).inter (hU j)) (b.continuous i j)
  · intro i j x
    exact intCast_scalarDifferentialForm_zero ((hU i).inter (hU j)) (b.continuous i j) x
  · intro i j k x
    dsimp only
    have he := hb i j k x x.property
    unfold IntegerCechOne.d at he
    exact_mod_cast he

theorem CechRefinement.cast_two_coeff (r : CechRefinement U V)
    (c : IntegerCechTwo U) (i j k : κ) (x : triple V i j k) :
    ((r.two c).coeff i j k x : ℝ) = (c.coeff (r.index i) (r.index j) (r.index k) x : ℝ) := rfl

#print axioms IntegerCechTwo.cast_smooth
#print axioms IntegerCechTwo.cast_d_zero
#print axioms IntegerCechTwo.cast_delta_zero
#print axioms FixedCoverCechRelation.cast_smooth_coboundary
#print axioms CechRefinement.cast_two_coeff
end CannasHarness.Smooth.Ch30Chern
