import CannasHarness.CodexAIGCChapter11ContactAnnihilatorSignedSmoothAtlas
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold Topology
open Bundle Set Filter
namespace CannasHarness.Smooth.Ch11ContactAnnihilator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (H : ContactStructure E M)
local notation "IMdl" => 𝓘(ℝ,E)
local notation "Q" => MulAction.orbitRel.Quotient ℝˣ (Punctured H)

/-- Actual quotient point of a signed punctured covector. -/
def signedOrbitProjection (z : Punctured H) : Q := Quotient.mk _ z

theorem signedOrbit_base (z : Punctured H) :
    orbitQuotientCanonicalHomeomorph H (signedOrbitProjection H z) = z.val.proj := rfl

/-- Local slice obtained from the actual signed product by setting t=1,
then projecting to the actual orbit quotient. -/
def signedOrbitSlice (α : Form E M 1) {U : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (p : U) : Q :=
  signedOrbitProjection H (localSignedRay H α hα (p,⟨1,one_ne_zero⟩)).val

theorem signedOrbitSlice_base (α : Form E M 1) {U : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (p : U) :
    orbitQuotientCanonicalHomeomorph H (signedOrbitSlice H α hα p) = p := rfl

theorem signedOrbitSlice_eq_signedRay (α : Form E M 1) {U : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (p : U) (t : NonzeroReal) :
    signedOrbitSlice H α hα p = signedOrbitProjection H (localSignedRay H α hα (p,t)).val := by
  apply (orbitQuotientCanonicalHomeomorph H).injective
  rfl

abbrev SignedOrbitOver (U : Set M) :=
  {q : Q // orbitQuotientCanonicalHomeomorph H q ∈ U}

/-- The open quotient patch is homeomorphic to the base patch; the inverse
is defined by the actual signed t=1 slice, not an abstract inverse. -/
def signedOrbitLocalHomeomorph (α : Form E M 1) {U : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) :
    SignedOrbitOver H U ≃ₜ U where
  toFun q := ⟨orbitQuotientCanonicalHomeomorph H q.val,q.property⟩
  invFun p := ⟨signedOrbitSlice H α hα p,p.property⟩
  left_inv q := by
    apply Subtype.ext
    exact (orbitQuotientCanonicalHomeomorph H).injective rfl
  right_inv p := rfl
  continuous_toFun :=
    ((orbitQuotientCanonicalHomeomorph H).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    have he : signedOrbitSlice H α hα =
        (fun p : U => (orbitQuotientCanonicalHomeomorph H).symm p) := by
      funext p
      apply (orbitQuotientCanonicalHomeomorph H).injective
      exact ((orbitQuotientCanonicalHomeomorph H).apply_symm_apply p).symm
    rw [he]
    exact (orbitQuotientCanonicalHomeomorph H).symm.continuous.comp continuous_subtype_val

def signedOrbitOpenOver {U : Set M} (hU : IsOpen U) : TopologicalSpace.Opens Q :=
  ⟨_,(orbitQuotientCanonicalHomeomorph H).continuous.isOpen_preimage U hU⟩

/-- Local quotient model chart built from the genuine open signed orbit patch. -/
def signedOrbitModelChart (α : Form E M 1) {U : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (q₀ : SignedOrbitOver H U) (a : M) : OpenPartialHomeomorph Q E := by
  let S := signedOrbitOpenOver H hU
  let Uo : TopologicalSpace.Opens M := ⟨U,hU⟩
  let eS := S.openPartialHomeomorphSubtypeCoe ⟨q₀⟩
  let eU := Uo.openPartialHomeomorphSubtypeCoe ⟨⟨orbitQuotientCanonicalHomeomorph H q₀.val,q₀.property⟩⟩
  exact ((eS.symm.transHomeomorph (signedOrbitLocalHomeomorph H α hα)).trans eU).trans (chartAt E a)

theorem signedOrbitModelChart_source (α : Form E M 1) {U : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (q₀ : SignedOrbitOver H U) (a : M) (q : Q) :
    q ∈ (signedOrbitModelChart H α hα hU q₀ a).source ↔
      orbitQuotientCanonicalHomeomorph H q ∈ U ∧
      orbitQuotientCanonicalHomeomorph H q ∈ (chartAt E a).source := by
  let S := signedOrbitOpenOver H hU
  let eS := S.openPartialHomeomorphSubtypeCoe ⟨q₀⟩
  have hs : eS.symm.source = (S : Set Q) :=
    S.openPartialHomeomorphSubtypeCoe_target ⟨q₀⟩
  simp only [signedOrbitModelChart,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.transHomeomorph_source,Set.mem_inter_iff,Set.mem_preimage]
  constructor
  · rintro ⟨⟨hu,_⟩,hv⟩
    have hu' : q ∈ (S : Set Q) := hs ▸ hu
    refine ⟨hu',?_⟩
    have eq : eS.symm q = ⟨q,hu'⟩ := by
      have h₁ : (⟨q,hu'⟩ : S) ∈ eS.source := by
        dsimp [eS]
        exact mem_univ _
      exact eS.left_inv h₁
    change orbitQuotientCanonicalHomeomorph H (eS.symm q).val ∈ (chartAt E a).source at hv
    rwa [eq] at hv
  · rintro ⟨hu,hc⟩
    have hu' : q ∈ (S : Set Q) := hu
    have hz : (⟨q,hu'⟩ : S) ∈ eS.source := by
      dsimp [eS]
      exact mem_univ _
    have he : eS.symm q = ⟨q,hu'⟩ := eS.left_inv hz
    refine ⟨⟨hs.symm ▸ hu',?_⟩,?_⟩
    · exact mem_univ _
    · change orbitQuotientCanonicalHomeomorph H (eS.symm q).val ∈ (chartAt E a).source
      rwa [he]

#print axioms signedOrbitSlice_eq_signedRay
#print axioms signedOrbitLocalHomeomorph
#print axioms signedOrbitModelChart_source

theorem signedOrbitModelChart_apply (α : Form E M 1) {U : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (q₀ : SignedOrbitOver H U) (a : M) (q : SignedOrbitOver H U) :
    signedOrbitModelChart H α hα hU q₀ a q.val = chartAt E a (orbitQuotientCanonicalHomeomorph H q.val) := by
  let S := signedOrbitOpenOver H hU
  let eS := S.openPartialHomeomorphSubtypeCoe ⟨q₀⟩
  have hq : q ∈ eS.source := by
    dsimp [eS]
    exact mem_univ (q : S)
  have he : eS.symm q.val = q := eS.left_inv hq
  change chartAt E a (orbitQuotientCanonicalHomeomorph H (eS.symm q.val).val) = _
  rw [he]

theorem signedOrbitModelChart_symm_base (α : Form E M 1) {U : Set M}
    (hα : IsDefiningFormOn H.hyperplanes α U) (hU : IsOpen U)
    (q₀ : SignedOrbitOver H U) (a : M) (y : E)
    (hy : y ∈ (signedOrbitModelChart H α hα hU q₀ a).target) :
    orbitQuotientCanonicalHomeomorph H ((signedOrbitModelChart H α hα hU q₀ a).symm y) =
      (chartAt E a).symm y := by
  let e := signedOrbitModelChart H α hα hU q₀ a
  let q := e.symm y
  have hq : q ∈ e.source := e.symm.map_source hy
  obtain ⟨hu,hc⟩ := (signedOrbitModelChart_source H α hα hU q₀ a q).mp hq
  have he : e q = y := e.right_inv hy
  change signedOrbitModelChart H α hα hU q₀ a q = y at he
  rw [signedOrbitModelChart_apply H α hα hU q₀ a ⟨q,hu⟩] at he
  change orbitQuotientCanonicalHomeomorph H q = (chartAt E a).symm y
  rw [← he,(chartAt E a).left_inv hc]

theorem signedOrbitModelChart_transition_smooth (α β : Form E M 1)
    {U V : Set M} (hα : IsDefiningFormOn H.hyperplanes α U) (hβ : IsDefiningFormOn H.hyperplanes β V)
    (hU : IsOpen U) (hV : IsOpen V) (q₀ : SignedOrbitOver H U) (r₀ : SignedOrbitOver H V)
    (a b : M) :
    let e := signedOrbitModelChart H α hα hU q₀ a
    let f := signedOrbitModelChart H β hβ hV r₀ b
    ContDiffOn ℝ ∞ (e.symm ≫ₕ f) (e.symm ≫ₕ f).source := by
  dsimp only
  let e := signedOrbitModelChart H α hα hU q₀ a
  let f := signedOrbitModelChart H β hβ hV r₀ b
  intro y hy
  change y ∈ (e.symm ≫ₕ f).source at hy
  have he : y ∈ e.target := hy.1
  have hf : e.symm y ∈ f.source := hy.2
  have hsrc : e.symm y ∈ e.source := e.symm.map_source he
  have hma := ((signedOrbitModelChart_source H α hα hU q₀ a _).mp hsrc).2
  have hmb := ((signedOrbitModelChart_source H β hβ hV r₀ b _).mp hf).2
  have hh := signedOrbitModelChart_symm_base H α hα hU q₀ a y he
  have hA : y ∈ (chartAt E a).target := by
    have h := e.right_inv he
    have hu := ((signedOrbitModelChart_source H α hα hU q₀ a _).mp hsrc).1
    change signedOrbitModelChart H α hα hU q₀ a (e.symm y) = y at h
    rw [signedOrbitModelChart_apply H α hα hU q₀ a ⟨e.symm y,hu⟩] at h
    exact h ▸ (chartAt E a).map_source hma
  have hB : (chartAt E a).symm y ∈ (chartAt E b).source := hh ▸ hmb
  have ht : ContDiffAt ℝ ∞ ((chartAt E b) ∘ (chartAt E a).symm) y := by
    have ha : ContMDiffAt IMdl IMdl ∞ (chartAt E a).symm y :=
      (contMDiffOn_chart_symm (I := IMdl) (n := ∞) _ hA).contMDiffAt ((chartAt E a).open_target.mem_nhds hA)
    have hb : ContMDiffAt IMdl IMdl ∞ (chartAt E b) ((chartAt E a).symm y) :=
      (contMDiffOn_chart (I := IMdl) (n := ∞) _ hB).contMDiffAt ((chartAt E b).open_source.mem_nhds hB)
    exact (hb.comp y ha).contDiffAt
  apply (ht.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(e.symm ≫ₕ f).open_source.mem_nhds hy] with y' hy'
  have hu := ((signedOrbitModelChart_source H β hβ hV r₀ b _).mp hy'.2).1
  change signedOrbitModelChart H β hβ hV r₀ b (e.symm y') = _
  rw [signedOrbitModelChart_apply H β hβ hV r₀ b ⟨e.symm y',hu⟩,
    signedOrbitModelChart_symm_base H α hα hU q₀ a y' hy'.1]
  rfl

#print axioms signedOrbitModelChart_transition_smooth


/-- A preferred chart chosen from the genuine signed orbit slices. -/
def signedOrbitModelChartAt (q : Q) : OpenPartialHomeomorph Q E := by
  let p := orbitQuotientCanonicalHomeomorph H q
  let h := H.locally_defined p
  exact signedOrbitModelChart H h.choose_spec.2.2.choose h.choose_spec.2.2.choose_spec
    h.choose_spec.1 ⟨q,h.choose_spec.2.1⟩ p

theorem mem_signedOrbitModelChartAt_source (q : Q) :
    q ∈ (signedOrbitModelChartAt H q).source := by
  let p := orbitQuotientCanonicalHomeomorph H q
  let h := H.locally_defined p
  exact (signedOrbitModelChart_source H h.choose_spec.2.2.choose h.choose_spec.2.2.choose_spec
    h.choose_spec.1 ⟨q,h.choose_spec.2.1⟩ p q).mpr
      ⟨h.choose_spec.2.1,mem_chart_source E p⟩

@[reducible] def signedOrbitChartedSpace : ChartedSpace E Q where
  atlas := range (signedOrbitModelChartAt H)
  chartAt := signedOrbitModelChartAt H
  mem_chart_source := mem_signedOrbitModelChartAt_source H
  chart_mem_atlas q := ⟨q,rfl⟩

theorem signedOrbitIsManifold :
    letI := signedOrbitChartedSpace H
    IsManifold IMdl ∞ Q := by
  letI := signedOrbitChartedSpace H
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e ∈ range (signedOrbitModelChartAt H) at he
  change f ∈ range (signedOrbitModelChartAt H) at hf
  obtain ⟨q,rfl⟩ := he
  obtain ⟨r,rfl⟩ := hf
  let p := orbitQuotientCanonicalHomeomorph H q
  let b := orbitQuotientCanonicalHomeomorph H r
  let h := H.locally_defined p
  let j := H.locally_defined b
  have hx := signedOrbitModelChart_transition_smooth H h.choose_spec.2.2.choose j.choose_spec.2.2.choose
    h.choose_spec.2.2.choose_spec j.choose_spec.2.2.choose_spec h.choose_spec.1 j.choose_spec.1
    ⟨q,h.choose_spec.2.1⟩ ⟨r,j.choose_spec.2.1⟩ p b
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,preimage_id,range_id,inter_univ,signedOrbitModelChartAt] using hx

/-- The actual orbit homeomorphism is a diffeomorphism in the charted
quotient obtained by the independent signed-ray slices. -/
def signedOrbitDiffeomorph :
    letI := signedOrbitChartedSpace H
    Q ≃ₘ⟮IMdl,IMdl⟯ M := by
  letI := signedOrbitChartedSpace H
  letI := signedOrbitIsManifold H
  let A := orbitQuotientCanonicalHomeomorph H
  refine { toEquiv := A.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · intro q
    let p := A q
    let e := signedOrbitModelChartAt H q
    let h := H.locally_defined p
    have hq := mem_signedOrbitModelChartAt_source H q
    have he : ContMDiffAt IMdl IMdl ∞ e q :=
      (contMDiffOn_chart (I := IMdl) (n := ∞) _ hq).contMDiffAt (e.open_source.mem_nhds hq)
    have hq' : e q = chartAt E p p :=
      signedOrbitModelChart_apply H h.choose_spec.2.2.choose h.choose_spec.2.2.choose_spec
        h.choose_spec.1 ⟨q,h.choose_spec.2.1⟩ p ⟨q,h.choose_spec.2.1⟩
    have hx : e q ∈ (chartAt E p).target := hq'.symm ▸ (chartAt E p).map_source (mem_chart_source E p)
    have hi : ContMDiffAt IMdl IMdl ∞ (chartAt E p).symm (e q) :=
      (contMDiffOn_chart_symm (I := IMdl) (n := ∞) _ hx).contMDiffAt ((chartAt E p).open_target.mem_nhds hx)
    apply (hi.comp q he).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hq] with r hr
    have hs := (signedOrbitModelChart_source H h.choose_spec.2.2.choose h.choose_spec.2.2.choose_spec
      h.choose_spec.1 ⟨q,h.choose_spec.2.1⟩ p r).mp hr
    change A r = (chartAt E p).symm (e r)
    have ht := signedOrbitModelChart_apply H h.choose_spec.2.2.choose h.choose_spec.2.2.choose_spec
      h.choose_spec.1 ⟨q,h.choose_spec.2.1⟩ p ⟨r,hs.1⟩
    change e r = _ at ht
    rw [ht,(chartAt E p).left_inv hs.2]
  · intro p
    let q := A.symm p
    let b := A q
    let e := signedOrbitModelChartAt H q
    let h := H.locally_defined b
    have hb : b = p := A.apply_symm_apply p
    have hbp : p ∈ (chartAt E b).source := hb ▸ mem_chart_source E b
    have hh : ContMDiffAt IMdl IMdl ∞ (chartAt E b) p :=
      (contMDiffOn_chart (I := IMdl) (n := ∞) _ hbp).contMDiffAt ((chartAt E b).open_source.mem_nhds hbp)
    have hy : chartAt E b p = e q := by
      rw [← hb]
      exact (signedOrbitModelChart_apply H h.choose_spec.2.2.choose h.choose_spec.2.2.choose_spec
        h.choose_spec.1 ⟨q,h.choose_spec.2.1⟩ b ⟨q,h.choose_spec.2.1⟩).symm
    have hq := mem_signedOrbitModelChartAt_source H q
    have hyt : chartAt E b p ∈ e.target := hy.symm ▸ e.map_source hq
    have hs : ContMDiffAt IMdl IMdl ∞ e.symm (chartAt E b p) :=
      (contMDiffOn_chart_symm (I := IMdl) (n := ∞) _ hyt).contMDiffAt (e.open_target.mem_nhds hyt)
    apply (hs.comp p hh).congr_of_eventuallyEq
    have hpc : ContinuousAt (chartAt E b) p := hh.continuousAt
    filter_upwards [(chartAt E b).open_source.mem_nhds hbp,
      hpc.eventually (e.open_target.mem_nhds hyt)] with x hx tx
    change A.symm x = e.symm (chartAt E b x)
    apply A.injective
    rw [A.apply_symm_apply]
    exact ((signedOrbitModelChart_symm_base H h.choose_spec.2.2.choose h.choose_spec.2.2.choose_spec
      h.choose_spec.1 ⟨q,h.choose_spec.2.1⟩ b (chartAt E b x) tx).trans ((chartAt E b).left_inv hx)).symm

#print axioms signedOrbitIsManifold
#print axioms signedOrbitDiffeomorph


/-- The orbit map is smooth for the actual signed total-space and quotient
atlases and agrees under the quotient diffeomorphism with cotangent projection. -/
theorem signedOrbitProjection_contMDiff :
    letI := puncturedSignedChartedSpace H
    letI := signedOrbitChartedSpace H
    ContMDiff 𝓘(ℝ,E × ℝ) IMdl ∞ (signedOrbitProjection H) := by
  letI := puncturedSignedChartedSpace H
  letI := signedOrbitChartedSpace H
  let A := signedOrbitDiffeomorph H
  have hπ : ContMDiff 𝓘(ℝ,CotangentModel E) IMdl ∞
      (fun w : CotangentBundle E M => w.proj) := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.contMDiff_proj (CotangentFiber E M)
  have h := A.contMDiff_invFun.comp (hπ.comp (puncturedSignedInclusion_contMDiff H))
  have he : ⇑A.symm ∘ (fun w : CotangentBundle E M => w.proj) ∘
      (fun w : Punctured H => w.val) = signedOrbitProjection H := by
    funext z
    apply A.injective
    change A (A.symm z.val.proj) = A (signedOrbitProjection H z)
    rw [A.apply_symm_apply]
    exact (signedOrbit_base H z).symm
  rw [← he]
  exact h

#print axioms signedOrbitProjection_contMDiff

end CannasHarness.Smooth.Ch11ContactAnnihilator

