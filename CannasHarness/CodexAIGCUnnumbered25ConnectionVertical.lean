import CannasHarness.CodexAIGCUnnumbered25ConnectionAffine

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25ConnectionAffine

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Local principal triviality identifies the vertical tangent kernel with
the image of the infinitesimal action of the Lie algebra at every point. -/
theorem fundamental_image_eq_vertical (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π) (p : M) :
    Set.range (fun X : TangentSpace 𝓘(ℝ, D) (1 : G) => ψ.fundamental X p) =
    (↑(verticalSpace (E := E) (F := F) π p) : Set (TangentSpace 𝓘(ℝ, E) p)) := by
  obtain ⟨U, hU, hpU, e, hes, het, he, he', hbase, hgroup⟩ := hπ.locally_trivial (π p)
  have ep : p ∈ e.source := hes ▸ hpU
  let orb : G → M := fun g => ψ.action g p
  have orb1 : orb 1 = p := ψ.one p
  have hOrb : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ orb :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hbaseOrb (g : G) : π (orb g) = π p := by
    have h : orb g ∈ ψ.orbit p := ⟨g, rfl⟩
    rw [← hπ.fibers p] at h
    exact h
  have hOrbSource (g : G) : orb g ∈ e.source := by
    rw [hes]
    change π (orb g) ∈ U
    rwa [hbaseOrb]
  have eh : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, F).prod 𝓘(ℝ, D)) e p :=
    ((he p ep).contMDiffAt (e.open_source.mem_nhds ep)).mdifferentiableAt (by simp)
  have ehi : MDifferentiableAt (𝓘(ℝ, F).prod 𝓘(ℝ, D)) 𝓘(ℝ, E) e.symm (e p) :=
    ((he' _ (e.map_source ep)).contMDiffAt (e.open_target.mem_nhds (e.map_source ep))).mdifferentiableAt
      (by simp)
  let de : E →L[ℝ] F × D := mfderiv 𝓘(ℝ, E) (𝓘(ℝ, F).prod 𝓘(ℝ, D)) e p
  have de_inj : Function.Injective de := by
    have heq : e.symm ∘ e =ᶠ[𝓝 p] id :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds ep) (fun q hq => e.left_inv hq)
    have hh := heq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
    rw [mfderiv_comp p ehi eh, mfderiv_id] at hh
    intro v w hvw
    have := congrArg (fun x => mfderiv (𝓘(ℝ,F).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) e.symm (e p) x) hvw
    exact (congrArg (fun L : E →L[ℝ] E => L v) hh).symm.trans
      (this.trans (congrArg (fun L : E →L[ℝ] E => L w) hh))
  have hdeFst (v : E) : (de v).1 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ,F) π p v := by
    have heq : Prod.fst ∘ e =ᶠ[𝓝 p] π :=
      Filter.eventuallyEq_of_mem (e.open_source.mem_nhds ep) hbase
    have hh := heq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F))
    rw [mfderiv_comp p mdifferentiableAt_fst eh, mfderiv_fst] at hh
    exact congrArg (fun L : E →L[ℝ] F => L v) hh
  let r : G → G := fun g => g * (e p).2
  let ri : G → G := fun g => g * (e p).2⁻¹
  have hr : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ r := contMDiff_id.mul contMDiff_const
  have hri : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ ri := contMDiff_id.mul contMDiff_const
  have dr_surj : Function.Surjective
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) r 1 : D →L[ℝ] D) := by
    intro w
    refine ⟨mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) ri (r 1) w, ?_⟩
    have hr1 : ri (r 1) = 1 := by simp [ri, r]
    have hid : r ∘ ri = id := by funext g; simp [r, ri, mul_assoc]
    have hh := mfderiv_congr (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,D)) (x := r 1) hid
    rw [mfderiv_comp (r 1) (hr.mdifferentiableAt (by simp))
      (hri.mdifferentiableAt (by simp)), mfderiv_id] at hh
    have hw := congrArg (fun L : D →L[ℝ] D => L w) hh
    change mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) r (ri (r 1)) (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) ri (r 1) w) = w at hw
    rw [hr1] at hw
    exact hw
  have hOrbDiff : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) orb 1 :=
    hOrb.mdifferentiableAt (by simp)
  have heOrb : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,F).prod 𝓘(ℝ,D)) e (orb 1) :=
    orb1 ▸ eh
  have hdeOrbSnd (X : D) : (de (ψ.fundamental X p)).2 =
      mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) r 1 X := by
    have heq : Prod.snd ∘ e ∘ orb = r := by
      funext g
      exact hgroup p ep g
    have hh := mfderiv_congr (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,D)) (x := (1 : G)) heq
    rw [mfderiv_comp 1 mdifferentiableAt_snd (heOrb.comp 1 hOrbDiff), mfderiv_snd,
      mfderiv_comp 1 heOrb hOrbDiff] at hh
    have hh' := congrArg (fun L : D →L[ℝ] D => L X) hh
    rw [orb1] at hh'
    exact hh'
  have hdπOrb (X : D) : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) π p (ψ.fundamental X p) = 0 := by
    have heq : π ∘ orb = fun _ => π p := funext hbaseOrb
    have hh := mfderiv_congr (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,F)) (x := (1 : G)) heq
    rw [mfderiv_comp 1 (hπ.projection_smooth.mdifferentiableAt (by simp)) hOrbDiff,
      mfderiv_const] at hh
    have hh' := congrArg (fun L : D →L[ℝ] F => L X) hh
    rw [orb1] at hh'
    exact hh'
  ext v
  constructor
  · rintro ⟨X,rfl⟩
    exact hdπOrb X
  · intro hv
    obtain ⟨X,hX⟩ := dr_surj (de v).2
    refine ⟨X, de_inj (Prod.ext ?_ ?_)⟩
    · rw [hdeFst, hdeFst, hdπOrb]
      exact hv.symm
    · exact (hdeOrbSnd X).trans hX

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The horizontality in the affine model is the literal annihilation of
the derivative kernel of the principal bundle projection. -/
theorem horizontal_iff_vanishes_on_vertical (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π) (a : LieValuedOneForm E M D) :
    (∀ (X : TangentSpace 𝓘(ℝ,D) (1 : G)) (p : M), a p (ψ.fundamental X p) = 0) ↔
      ∀ (p : M) (v : TangentSpace 𝓘(ℝ,E) p), v ∈ verticalSpace (F := F) π p → a p v = 0 := by
  constructor
  · intro ha p v hv
    have hv' : v ∈ Set.range (fun X : D => ψ.fundamental X p) :=
      (fundamental_image_eq_vertical ψ π hπ p).symm ▸ hv
    obtain ⟨X, rfl⟩ := hv'
    exact ha X p
  · intro ha X p
    apply ha p
    change ψ.fundamental X p ∈ (↑(verticalSpace (E := E) (F := F) π p) : Set (TangentSpace 𝓘(ℝ,E) p))
    rw [← fundamental_image_eq_vertical ψ π hπ p]
    exact Set.mem_range_self X

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Exact membership criterion for the book's `(Ω¹_horiz ⊗ 𝔤)^G`,
expressed natively as Lie-algebra-valued one-forms. -/
theorem mem_differenceForms_iff (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := F) ψ π) (a : LieValuedOneForm E M D) :
    a ∈ differenceForms ψ ↔
      (∀ p : M, ContDiffOn ℝ ∞ (LieValuedOneForm.inChart a p) (chartAt E p).target) ∧
      (∀ (g : G) (p : M) (v : TangentSpace 𝓘(ℝ, E) p),
        let dg := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ.action g) p
        a (ψ.action g p) (dg v) = adjointAtOne (D := D) g (a p v)) ∧
      (∀ (p : M) (v : TangentSpace 𝓘(ℝ,E) p), v ∈ verticalSpace (F := F) π p → a p v = 0) := by
  constructor
  · intro h
    exact ⟨h.smooth, h.equivariant, (horizontal_iff_vanishes_on_vertical ψ π hπ a).mp h.horizontal⟩
  · rintro ⟨hs, he, hh⟩
    exact ⟨hs, he, (horizontal_iff_vanishes_on_vertical ψ π hπ a).mpr hh⟩

#print axioms fundamental_image_eq_vertical
#print axioms horizontal_iff_vanishes_on_vertical
#print axioms mem_differenceForms_iff

end CannasHarness.Smooth.Ch25ConnectionAffine
