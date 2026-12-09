import CannasHarness.CodexAIGCChapter24NativeSmoothOverlapLift
import CannasHarness.CodexAIGCChapter24NativeDiskFace
import CannasHarness.CodexAIGCChapter24NativeEquivariantQuotient

/-! The local smooth lift descends to the literal previously modeled
orbit quotient. It represents the overlap transition of any two
certified projection-commuting disk charts. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "F" => (D →L[ℝ] ℝ)

variable {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
  {hμ : IsMomentMap ψ η μ} {p : M} {P : E →L[ℝ] (orbitLinear ψ p).range}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

abbrev NativeSmoothOverlapDisk.toLevel (S : NativeSmoothOverlapDisk ψ μ p P K)
    {ξ : F} (hξ : μ p = ξ) (u : S.disk) : NativeMomentLevel μ ξ :=
  ⟨S.param u.val,(S.level_and_zero u.val u.property).1.trans hξ⟩

abbrev NativeSmoothOverlapDisk.modelAction (S : NativeSmoothOverlapDisk ψ μ p P K) :
    MulAction (ψ.stabilizer p) S.disk :=
  nativeModelDiskAction S.linear S.linear_one S.linear_mul S.disk S.invariant

/-- Reuse the verified local-retraction quotient theorem on the exact
smooth-gauge disk. No ambient chart or final orbit topology is changed. -/
theorem NativeSmoothOverlapDisk.exists_nativeQuotientChart
    (S : NativeSmoothOverlapDisk ψ μ p P K) (ξ : F) (hξ : μ p = ξ) :
    let X := NativeMomentLevel μ ξ
    letI := commMomentLevelAction ψ η μ hμ ξ
    let Q := Quotient (MulAction.orbitRel G X)
    let π := Quotient.mk (MulAction.orbitRel G X)
    letI := S.modelAction
    ∃ U : Set Q, IsOpen U ∧ π ⟨p,hξ⟩ ∈ U ∧
      ∃ e : Quotient (MulAction.orbitRel (ψ.stabilizer p) S.disk) ≃ₜ U,
        ∀ v : S.disk, (e (Quotient.mk (MulAction.orbitRel (ψ.stabilizer p) S.disk) v)).val =
          π (S.toLevel hξ v) := by
  dsimp only
  let X := NativeMomentLevel μ ξ
  let H := ψ.stabilizer p
  letI := commMomentLevelAction ψ η μ hμ ξ
  letI : ContinuousSMul G X := ⟨by
    change Continuous (fun z : G × X ↦ (⟨ψ.action z.1 z.2.val,_⟩ : X))
    exact (ψ.smooth.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  letI := S.modelAction
  let R : Set X := {x | x.val ∈ S.visible ∧ P (S.C.map x.val) = 0}
  let f : S.disk → X := S.toLevel hξ
  have hRf (v : S.disk) : f v ∈ R :=
    ⟨S.param_visible v.val v.property,(S.level_and_zero v.val v.property).2⟩
  have hFr (x : X) (hx : x ∈ R) : f ⟨S.read x.val,hx.1.2⟩ = x := by
    apply Subtype.ext
    exact S.param_read x.val hx.1 (x.property.trans hξ.symm) hx.2
  have hInv (h : H) : MapsTo ((h : G) • ·) R R := by
    intro x hx
    let v : S.disk := ⟨S.read x.val,hx.1.2⟩
    have he : (h : G) • f v = f (h • v) :=
      Subtype.ext (S.inverse_equivariant h _ hx.1.2).symm
    have hxEq : (h : G) • x = f (h • v) :=
      (congrArg ((h : G) • ·) (hFr x hx)).symm.trans he
    change (h : G) • x ∈ R
    rw [hxEq]
    exact hRf _
  letI := sliceRestrictedAction H R hInv
  have hOnly (x : X) (hx : x ∈ R) (y : X) (hy : y ∈ R) (g : G) (hxy : g • x = y) :
      g ∈ H := by
    have hh : ψ.action g (f ⟨S.read x.val,hx.1.2⟩).val = (f ⟨S.read y.val,hy.1.2⟩).val := by
      rw [hFr x hx,hFr y hy]
      exact congrArg Subtype.val hxy
    exact S.transports_only _ hx.1.2 _ hy.1.2 g hh
  let t : M → M := fun x ↦ ψ.action (S.gauge.move x) x
  let W₀ := S.gauge.domain ∩ t ⁻¹' S.visible
  let W : Set X := Subtype.val ⁻¹' W₀
  have hW : IsOpen W :=
    (S.gauge.smooth_corrected.continuousOn.isOpen_inter_preimage S.gauge.open_domain
      S.open_visible).preimage continuous_subtype_val
  have hRγ (x : X) (hx : x ∈ R) : S.gauge.move x.val = 1 := by
    have hxU : x.val ∈ S.gauge.domain := by
      have he := S.in_gauge (S.read x.val) hx.1.2
      change S.param (S.read x.val) ∈ S.gauge.domain at he
      rwa [S.param_read x.val hx.1 (x.property.trans hξ.symm) hx.2] at he
    exact S.gauge.identity_on_zero x.val hxU hx.2
  have hRW : R ⊆ W := by
    intro x hx
    have hxU : x.val ∈ S.gauge.domain := by
      have he := S.in_gauge (S.read x.val) hx.1.2
      change S.param (S.read x.val) ∈ S.gauge.domain at he
      rwa [S.param_read x.val hx.1 (x.property.trans hξ.symm) hx.2] at he
    refine ⟨hxU,?_⟩
    change ψ.action (S.gauge.move x.val) x.val ∈ S.visible
    rw [hRγ x hx,ψ.one]
    exact hx.1
  let r₀ : W → X := fun x ↦ S.gauge.move x.val.val • x.val
  have hr₀R (x : W) : r₀ x ∈ R :=
    ⟨x.property.2,S.gauge.solves x.val.val x.property.1⟩
  let r : W → R := fun x ↦ ⟨r₀ x,hr₀R x⟩
  have hg : Continuous (fun x : W ↦ S.gauge.move x.val.val) :=
    S.gauge.smooth_move.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x ↦ x.property.1)
  have hr : Continuous r := (hg.smul continuous_subtype_val).subtype_mk _
  have hFix (x : R) : (r ⟨x.val,hRW x.property⟩).val = x.val := by
    change S.gauge.move x.val.val • x.val = x.val
    rw [hRγ x.val x.property,one_smul]
  have hOrb (x : W) : ∃ g : G, g • x.val = (r x).val := ⟨S.gauge.move x.val.val,rfl⟩
  obtain ⟨j,hj,hjEq⟩ := exists_sliceQuotient_openEmbedding H R hInv hOnly W hW hRW r hr hFix hOrb
  let fr : S.disk → R := fun v ↦ ⟨f v,hRf v⟩
  let rf : R → S.disk := fun x ↦ ⟨S.read x.val.val,x.property.1.2⟩
  have hfr : Continuous fr := by
    have ha := S.smooth_param.continuousOn.comp_continuous continuous_subtype_val
      (fun v : S.disk ↦ v.property)
    exact (ha.subtype_mk _).subtype_mk _
  have hrf : Continuous rf := by
    have ha := S.smooth_read.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x : R ↦ x.property.1.1)
    exact ha.subtype_mk _
  let e : S.disk ≃ₜ R :=
    ⟨⟨fr,rf,fun v ↦ Subtype.ext (S.read_param v.val v.property),
      fun x ↦ Subtype.ext (hFr x.val x.property)⟩,hfr,hrf⟩
  have he (h : H) (v : S.disk) : e (h • v) = h • e v :=
    Subtype.ext (Subtype.ext (S.inverse_equivariant h v.val v.property))
  let q := (equivariantOrbitQuotientHomeomorph e he).trans hj.toIsEmbedding.toHomeomorph
  have hQ (v : S.disk) :
      (q (Quotient.mk (MulAction.orbitRel H S.disk) v)).val =
      Quotient.mk (MulAction.orbitRel G X) (f v) := by
    change j (equivariantOrbitQuotientHomeomorph e he
      (Quotient.mk (MulAction.orbitRel H S.disk) v)) = _
    rw [equivariantOrbitQuotientHomeomorph_mk]
    exact hjEq (e v)
  refine ⟨range j,hj.isOpen_range,?_,q,hQ⟩
  let v : S.disk := ⟨0,S.zero_in⟩
  have hp : f v = (⟨p,hξ⟩ : X) := by
    apply Subtype.ext
    change S.cut.symm ((μ p,0),0) = p
    rw [← S.center,S.cut.left_inv S.at_base]
  exact ⟨Quotient.mk (MulAction.orbitRel H R) (e v),hp ▸ hQ v⟩

variable {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]
  {p₁ p₂ : M}
  {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range} {P₂ : E →L[ℝ] (orbitLinear ψ p₂).range}
  {S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁} {S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂}
  {g : G} {u₀ : K₁} {v₀ : K₂}

/-- The actual local lift fixes the represented class in the literal
moment-level quotient. -/
theorem nativeOverlapLift_quotient_eq (L : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀)
    (ξ : F) (h₁ : μ p₁ = ξ) (h₂ : μ p₂ = ξ)
    (u : K₁) (hu : u ∈ L.domain) :
    let X := NativeMomentLevel μ ξ
    letI := commMomentLevelAction ψ η μ hμ ξ
    let π := Quotient.mk (MulAction.orbitRel G X)
    π (S₁.toLevel h₁ ⟨u,L.in_source hu⟩) =
      π (S₂.toLevel h₂ ⟨nativeOverlapLift S₁ S₂ g u,L.lands_in hu⟩) := by
  dsimp only
  let X := NativeMomentLevel μ ξ
  letI := commMomentLevelAction ψ η μ hμ ξ
  apply Eq.symm
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  apply MulAction.mem_orbit_iff.mpr
  exact ⟨S₂.gauge.move (nativeOverlapInput S₁ g u) * g,Subtype.ext (L.lifted u hu).symm⟩

/-- Equality in the literal level quotient supplies the actual
transporter and hence the actual open smooth lift. -/
theorem exists_nativeOverlapLift_of_quotient_eq
    (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁) (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂)
    (ξ : F) (h₁ : μ p₁ = ξ) (h₂ : μ p₂ = ξ) (u : S₁.disk) (v : S₂.disk) :
    let X := NativeMomentLevel μ ξ
    letI := commMomentLevelAction ψ η μ hμ ξ
    let π := Quotient.mk (MulAction.orbitRel G X)
    π (S₁.toLevel h₁ u) = π (S₂.toLevel h₂ v) →
      ∃ g : G, ψ.action g (S₁.param u.val) = S₂.param v.val ∧
        Nonempty (NativeOverlapLiftPatch S₁ S₂ g u.val v.val) := by
  dsimp only
  intro h
  letI := commMomentLevelAction ψ η μ hμ ξ
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact h.symm))
  have he : ψ.action g (S₁.param u.val) = S₂.param v.val := congrArg Subtype.val hg
  exact ⟨g,he,exists_nativeOverlapLiftPatch S₁ S₂ hμ u.val u.property v.val v.property g he⟩

/-- On the overlap of any two certified disk charts into the original
quotient, the displayed smooth lift represents the actual transition,
namely the target chart inverse of the source-chart image. -/
theorem nativeOverlapLift_represents_quotient_transition
    (L : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀) (ξ : F) (h₁ : μ p₁ = ξ) (h₂ : μ p₂ = ξ) :
    let X := NativeMomentLevel μ ξ
    letI := commMomentLevelAction ψ η μ hμ ξ
    let Q := Quotient (MulAction.orbitRel G X)
    let π := Quotient.mk (MulAction.orbitRel G X)
    letI := S₁.modelAction
    letI := S₂.modelAction
    let Q₁ := Quotient (MulAction.orbitRel (ψ.stabilizer p₁) S₁.disk)
    let Q₂ := Quotient (MulAction.orbitRel (ψ.stabilizer p₂) S₂.disk)
    let π₁ := Quotient.mk (MulAction.orbitRel (ψ.stabilizer p₁) S₁.disk)
    let π₂ := Quotient.mk (MulAction.orbitRel (ψ.stabilizer p₂) S₂.disk)
    ∀ (U₁ U₂ : Set Q) (c₁ : Q₁ ≃ₜ U₁) (c₂ : Q₂ ≃ₜ U₂),
      (∀ a : S₁.disk, (c₁ (π₁ a)).val = π (S₁.toLevel h₁ a)) →
      (∀ b : S₂.disk, (c₂ (π₂ b)).val = π (S₂.toLevel h₂ b)) →
      ∀ (u : K₁) (hu : u ∈ L.domain),
        let a : S₁.disk := ⟨u,L.in_source hu⟩
        let b : S₂.disk := ⟨nativeOverlapLift S₁ S₂ g u,L.lands_in hu⟩
        ∃ h : (c₁ (π₁ a)).val ∈ U₂, c₂.symm ⟨(c₁ (π₁ a)).val,h⟩ = π₂ b := by
  dsimp only
  intro U₁ U₂ c₁ c₂ hc₁ hc₂ u hu
  letI := S₁.modelAction
  letI := S₂.modelAction
  let a : S₁.disk := ⟨u,L.in_source hu⟩
  let b : S₂.disk := ⟨nativeOverlapLift S₁ S₂ g u,L.lands_in hu⟩
  have he := nativeOverlapLift_quotient_eq (hμ := hμ) L ξ h₁ h₂ u hu
  have hc := (hc₁ a).trans (he.trans (hc₂ b).symm)
  have hm := (c₂ (Quotient.mk (MulAction.orbitRel (ψ.stabilizer p₂) S₂.disk) b)).property
  refine ⟨hc.symm ▸ hm,?_⟩
  apply c₂.injective
  rw [c₂.apply_symm_apply]
  exact Subtype.ext hc

end CannasHarness.Smooth.Ch24FiniteSlice
