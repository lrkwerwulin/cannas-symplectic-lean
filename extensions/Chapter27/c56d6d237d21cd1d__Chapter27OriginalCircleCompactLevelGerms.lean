import CannasHarness.Chapter27ActualRegularLocalLevelTopology
import CannasHarness.Chapter27ActualCompactLevelComponents
import CannasHarness.Chapter27ActualNativeSignedLevelFlags
import CannasHarness.Chapter27ActualCriticalNativeBoxLevelTransport
import CannasHarness.Chapter27OriginalCircleSignedSquareNormalForm
import Mathlib.Topology.LocallyConstant.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7200000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27OriginalLevelGerms
open Ch27MorseGenerator Ch27OriginalSignedNormal Ch27CriticalSlices Ch27ActualRegularChart

variable {M : Type*} [TopologicalSpace M]

/-- The exact two ORIGINAL ambient approach properties on a level.
No topology on the set of signs is needed for local constancy. -/
def actualLevelSideProfile (f : M → ℝ) (c : ℝ) (q : M) : Prop × Prop :=
  (q ∈ closure {x : M | f x < c},q ∈ closure {x : M | c < f x})

/-- An ambient original open neighborhood with controlled genuine
level slices and the same original approach profile at every point
of its relative center fiber. -/
def ActualLocalLevelGerm (f : M → ℝ) (c : ℝ) (p : M) (A : Set M) : Prop :=
  ∃ W : Set M, IsOpen W ∧ p∈W ∧ W⊆A ∧
    (∀ q ∈ W ∩ f ⁻¹' ({c} : Set ℝ), actualLevelSideProfile f c q = actualLevelSideProfile f c p) ∧
    ∃ δ>0, ∀ t : ℝ, |t-c|<δ →
      ((W ∩ f ⁻¹' {t}) = ∅ ∨ IsPathConnected (W ∩ f ⁻¹' {t})) ∧
      (((W ∩ f ⁻¹' {t}).Nonempty) ↔
        t=c ∨ (t<c ∧ (actualLevelSideProfile f c p).1) ∨
          (c<t ∧ (actualLevelSideProfile f c p).2))

variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- EVERY original point of EVERY circle moment level, including a
regular point on a critical value, has such a true controlled germ.
Critical construction uses the same original spectral normal form;
regular construction takes the IFT of the original scalar covector.
An arbitrarily prescribed open neighborhood can be used. -/
theorem actual_original_circle_controlled_level_germ
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (c : ℝ) (p : M) (hcp : μ p X = c)
    (A : Set M) (hA : IsOpen A) (hpA : p∈A) :
    ActualLocalLevelGerm (fun q : M => μ q X) c p A := by
  let f : M → ℝ := fun q => μ q X
  have hf : ContMDiff IE IR ∞ f := hμ.smooth.clm_apply contMDiff_const
  change ActualLocalLevelGerm f c p A
  have hfp : f p=c := hcp
  subst c
  by_cases hcrit : p ∈ momentCriticalSet (E := E) μ X
  · obtain ⟨_hFix,_d,_hPd,_hd0,hSigned⟩ :=
      exists_original_circle_signed_square_normal_form ψ w μ hμ hdim X hX p hcrit
    unfold OriginalCircleSignedNormalForm at hSigned
    obtain ⟨_hQ,_hB,_hNS,_hI,_hJ,hN,hP,e,hps,he0,_hs,_hc,_hci,heq,_hCrit⟩ := hSigned
    have hL := actual_native_signed_lower_flag_every_level_point f (f p) e heq p hps rfl
    have hR := actual_native_signed_upper_flag_every_level_point f (f p) e heq p hps rfl
    have hS (q : M) (hq : q∈e.source) (hfq : f q=f p) :
        actualLevelSideProfile f (f p) q = actualLevelSideProfile f (f p) p :=
      Prod.ext (propext ((actual_native_signed_lower_flag_every_level_point f (f p) e heq q hq hfq).trans hL.symm))
        (propext ((actual_native_signed_upper_flag_every_level_point f (f p) e heq q hq hfq).trans hR.symm))
    obtain ⟨W,hW,hWp,hWA,δ,hδ,H⟩ := actual_native_signed_chart_box_level_topology
      f p e hps he0 heq hN hP (A∩e.source) (hA.inter e.open_source) ⟨hpA,hps⟩
    refine ⟨W,hW,hWp,fun _ hq => (hWA hq).1,?_,δ,hδ,?_⟩
    · intro q hq
      exact hS q (hWA hq.1).2 (mem_singleton_iff.mp hq.2)
    · intro t ht
      obtain ⟨hC,hE⟩ := H t ht
      refine ⟨hC,?_⟩
      change (W ∩ f ⁻¹' {t}).Nonempty ↔ t=f p ∨
        (t<f p ∧ (actualLevelSideProfile f (f p) p).1) ∨
        (f p<t ∧ (actualLevelSideProfile f (f p) p).2)
      exact hE.trans (by simp only [actualLevelSideProfile,hL,hR])
  · have hp : mfderiv IE IR f p ≠ 0 := hcrit
    obtain ⟨W,hW,hWp,hWA,hBoth,δ,hδ,H⟩ :=
      exists_actual_regular_local_level_topology f hf p hp A hA hpA
    have hp' := hBoth p hWp
    refine ⟨W,hW,hWp,hWA,?_,δ,hδ,?_⟩
    · intro q hq
      have hq' : f q=f p := mem_singleton_iff.mp hq.2
      have hb : q ∈ closure {x : M | f x < f p} ∧ q ∈ closure {x : M | f p < f x} := by
        simpa only [hq'] using hBoth q hq.1
      exact Prod.ext (propext (iff_of_true hb.1 hp'.1)) (propext (iff_of_true hb.2 hp'.2))
    · intro t ht
      have h := H t ht
      refine ⟨Or.inr h,iff_of_true h.nonempty ?_⟩
      rcases lt_trichotomy t (f p) with hlt | he | hgt
      · exact Or.inr (Or.inl ⟨hlt,hp'.1⟩)
      · exact Or.inl he
      · exact Or.inr (Or.inr ⟨hgt,hp'.2⟩)

/-- Ambient up/down approach flags are actually locally constant on
the ORIGINAL level subtype. In particular across a level that contains
both critical and regular points. -/
theorem actual_original_circle_level_profile_locallyConstant
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) (c : ℝ) :
    IsLocallyConstant (fun q : {x : M | μ x X=c} =>
      actualLevelSideProfile (fun x : M => μ x X) c q.1) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro q
  obtain ⟨W,hW,hqW,_hWU,heq,_δ,_hδ,_H⟩ :=
    actual_original_circle_controlled_level_germ ψ w μ hμ hdim X hX c q.1 q.2
      univ isOpen_univ (mem_univ _)
  exact ⟨Subtype.val ⁻¹' W,hW.preimage continuous_subtype_val,hqW,fun y hy => heq y.1 ⟨hy,y.2⟩⟩

/-- The SAME actual up/down profile on each genuine connected
component of the ORIGINAL scalar level. Not a claim that different
components have the same profile. -/
theorem actual_original_circle_level_component_profile_constant
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) (c : ℝ)
    (x y : {q : M | μ q X=c}) (hy : y∈connectedComponent x) :
    actualLevelSideProfile (fun q : M => μ q X) c y.1 =
      actualLevelSideProfile (fun q : M => μ q X) c x.1 :=
  (actual_original_circle_level_profile_locallyConstant ψ w μ hμ hdim X hX c).apply_eq_of_isPreconnected
    isConnected_connectedComponent.isPreconnected hy mem_connectedComponent

/-- Compact original manifolds have finitely many components of EACH
original scalar level, INCLUDING levels at critical values. Their
components are clopen in the actual inherited level topology.
No given component census or local connectedness premise. -/
theorem actual_original_circle_level_components_finite [CompactSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) (c : ℝ) :
    Finite (ConnectedComponents {q : M | μ q X=c}) ∧
      ∀ q : {q : M | μ q X=c}, IsClopen (connectedComponent q) := by
  let f : M → ℝ := fun q => μ q X
  let K := f ⁻¹' ({c} : Set ℝ)
  have hf : ContMDiff IE IR ∞ f := hμ.smooth.clm_apply contMDiff_const
  have hK : IsClosed K := isClosed_singleton.preimage hf.continuous
  change Finite (ConnectedComponents K) ∧ ∀ q : K, IsClopen (connectedComponent q)
  apply actual_closed_fiber_finite_clopen_components K hK
  intro q hq A hA hqA
  have hq' : μ q X=c := mem_singleton_iff.mp hq
  obtain ⟨W,hW,hqW,hWA,_he,δ,hδ,H⟩ :=
    actual_original_circle_controlled_level_germ ψ w μ hμ hdim X hX c q hq' A hA hqA
  obtain ⟨hE,_hN⟩ := H c (by simpa only [sub_self,abs_zero] using hδ)
  refine ⟨W,hW,hqW,hWA,?_⟩
  rcases hE with hz | hpc
  · have hne : q∈W ∩ f ⁻¹' {c} := ⟨hqW,hq⟩
    rw [hz] at hne
    exact False.elim hne
  · exact hpc

#print axioms actual_original_circle_controlled_level_germ
#print axioms actual_original_circle_level_profile_locallyConstant
#print axioms actual_original_circle_level_component_profile_constant
#print axioms actual_original_circle_level_components_finite
end CannasHarness.Smooth.Ch27OriginalLevelGerms
