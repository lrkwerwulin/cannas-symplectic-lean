import CannasHarness.Chapter27OriginalHessianRepresentationInvariant
import Mathlib.Topology.Connected.TotallyDisconnected
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27NoDefiniteLine
open Ch27MorseFixed Ch27MorseGenerator Ch27OriginalInvariantHessian
open CannasHarness.Chapter28CompactFixedTangentAverage

section Linear
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [PreconnectedSpace G]

/-- A connected genuine continuous representation preserving a quadratic
form on an ACTUAL invariant real line fixes that line. The action on a
nonisotropic vector is derived to lie in the real pair {v,-v}; native
connectedness then gives real fixation. No supplied sign/eigenbasis or
trivial restricted representation is an input. -/
theorem invariant_nondegenerate_line_fixed (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ g u v, H (R g u) (R g v) = H u v)
    (S : Submodule ℝ E) (hS : Module.finrank ℝ S = 1)
    (hInv : ∀ g : G, ∀ u ∈ S, R g u ∈ S)
    (hSq : ∀ u : S, u ≠ 0 → H (u : E) (u : E) ≠ 0) :
    ∀ g : G, ∀ u ∈ S, R g u = u := by
  letI : Nontrivial S := Module.nontrivial_of_finrank_pos (by rw [hS]; norm_num)
  obtain ⟨v,hv⟩ := exists_ne (0 : S)
  have hsign (g : G) : R g (v : E) ∈ ({(v : E),-(v : E)} : Set E) := by
    obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hS
      (⟨R g (v : E),hInv g v v.2⟩ : S)
    have hrE : R g (v : E) = r • (v : E) := (congrArg (fun u : S => (u : E)) hr).symm
    have hQ := hH g (v : E) (v : E)
    rw [hrE] at hQ
    simp only [map_smul,smul_apply,smul_eq_mul] at hQ
    have hQ' : (r*r) * H (v : E) (v : E) = 1 * H (v : E) (v : E) := by
      simpa only [one_mul,mul_assoc] using hQ
    have hrr : r*r = 1 := mul_right_cancel₀ (hSq v hv) hQ'
    have hsq : r^2 = 1 := by simpa only [pow_two] using hrr
    rcases sq_eq_one_iff.mp hsq with hr | hr
    · change R g (v : E) = (v : E) ∨ R g (v : E) = -(v : E)
      exact Or.inl (hrE.trans (by rw [hr,one_smul]))
    · change R g (v : E) = (v : E) ∨ R g (v : E) = -(v : E)
      exact Or.inr (hrE.trans (by rw [hr,neg_one_smul]))
  have hOrbit : Continuous (fun g : G => R g (v : E)) := hR.clm_apply continuous_const
  have hFinite : ({(v : E),-(v : E)} : Set E).Finite :=
    (Set.finite_singleton (-(v : E))).insert (v : E)
  have hfix (g : G) : R g (v : E) = (v : E) := by
    have h := (isPreconnected_univ : IsPreconnected (univ : Set G)).constant_of_mapsTo
      hFinite.isDiscrete hOrbit.continuousOn (fun a _ha => hsign a)
      (x := g) (y := 1) (mem_univ g) (mem_univ 1)
    exact h.trans (by rw [map_one]; rfl)
  intro g u hu
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hS (⟨u,hu⟩ : S)
  have huE : r • (v : E) = u := congrArg (fun w : S => (w : E)) hr
  exact (congrArg (R g) huE).symm.trans ((map_smul (R g) r (v : E)).trans
    ((congrArg (fun z : E => r • z) (hfix g)).trans huE))

/-- If the true quadratic operator vanishes on the actual fixed vectors,
there is NO real1dimensional invariant nonisotropic/definite subspace.
This is a linear prerequisite, not identification of a geometric index. -/
theorem no_invariant_nondegenerate_line (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ g u v, H (R g u) (R g v) = H u v)
    (hKer : ∀ u ∈ fixedVectorSubspace R, H u = 0)
    (S : Submodule ℝ E) (hInv : ∀ g : G, ∀ u ∈ S, R g u ∈ S)
    (hSq : ∀ u : S, u ≠ 0 → H (u : E) (u : E) ≠ 0) : Module.finrank ℝ S ≠ 1 := by
  intro hS
  letI : Nontrivial S := Module.nontrivial_of_finrank_pos (by rw [hS]; norm_num)
  obtain ⟨v,hv⟩ := exists_ne (0 : S)
  have hfix : (v : E) ∈ fixedVectorSubspace R :=
    fun g => invariant_nondegenerate_line_fixed R hR H hH S hS hInv hSq g v v.2
  have hz : H (v : E) (v : E) = 0 := congrArg (fun A : E →L[ℝ] ℝ => A (v : E)) (hKer v hfix)
  exact hSq v hv hz

#print axioms invariant_nondegenerate_line_fixed
#print axioms no_invariant_nondegenerate_line
end Linear

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual original circle moment Hessian has no real1dimensional
invariant positive- OR negative-definite subspace. R and H are the true
original native derivative representation and the true Frechet Hessian.
No invariant Hessian or kernel is input; both were derived. S is an
actual native submodule with explicit true invariance/definiteness.

This does NOT yet construct/identify the negative spectral subspace of
an invariant metric-Hessian, so it is NOT a claim of geometric index
neq1, even index, or connected levels. -/
theorem exists_original_circle_no_invariant_definite_line
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      ∀ S : Submodule ℝ E,
        (∀ g : G, ∀ u ∈ S, fixedTangentRepresentation ψ p hpFix g u ∈ S) →
        ((∀ u ∈ S, u ≠ 0 → fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u u < 0) ∨
         (∀ u ∈ S, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u u)) →
        Module.finrank ℝ S ≠ 1 := by
  obtain ⟨hpFix,e,hpE,he0,he,hi,_hl,hker,_hsym,hH⟩ :=
    exists_original_circle_invariant_hessian ψ w μ hμ hdim X hX p hp
  let R := fixedTangentRepresentation ψ p hpFix
  let H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
  refine ⟨hpFix,e,hpE,he0,he,hi,?_⟩
  intro S hInv hDef
  apply no_invariant_nondegenerate_line R (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
    H hH (fun u hu => (hker u).mpr hu) S hInv
  intro u hu
  have huE : (u : E) ≠ 0 := fun hz => hu (Subtype.ext hz)
  rcases hDef with hNeg | hPos
  · exact ne_of_lt (hNeg u u.2 huE)
  · exact ne_of_gt (hPos u u.2 huE)

#print axioms exists_original_circle_no_invariant_definite_line
end Original
end CannasHarness.Smooth.Ch27NoDefiniteLine
