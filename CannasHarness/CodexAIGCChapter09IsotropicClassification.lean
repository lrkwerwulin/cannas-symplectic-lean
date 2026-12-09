import CannasHarness.CodexAIGCChapter09GotayBundle

/-!
# Weinstein's isotropic neighborhood classification

Cannas da Silva §9.2, PDF p.61 b001. The normal fibers are the literal
symplectic subquotients already defined in Chapter09EmbeddingTypes.
This file gives the statement and its precise smooth bundle interface,
not a construction of the subquotient bundles or a proof of Weinstein.
-/
set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Bundle Set TopologicalSpace

namespace CannasHarness.Smooth.Ch09EmbeddingTypes

universe u v

variable {F : Type v} {N : Type u} {E M E' M' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M']

abbrev NormalOrthogonal (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (p : N) :=
  ↥(symplecticNormalOrthogonal (F := F) S.inclusion w p)

abbrev NormalClass (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (p : N) :
    NormalOrthogonal S w p →ₗ[ℝ] IsotropicNormalFiber S w p :=
  ((tangentImage (F := F) S.inclusion p).comap
    (symplecticNormalOrthogonal (F := F) S.inclusion w p).subtype).mkQ

abbrev NormalTotal (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) (k : ℕ) :=
  Bundle.TotalSpace (KernelModel k) (IsotropicNormalFiber S w)

/-- Native smooth bundle data on the literal subquotient fibers. The
local lifting law fixes which sections are smooth: they are locally
represented by smooth sections of the ambient tangent bundle along the
embedding that take values in the actual symplectic orthogonals. -/
structure IsotropicNormalBundle (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) (k : ℕ) where
  topology : TopologicalSpace (NormalTotal S w k)
  fiberBundle : letI := topology; FiberBundle (KernelModel k) (IsotropicNormalFiber S w)
  vectorBundle : letI := topology; letI := fiberBundle
    VectorBundle ℝ (KernelModel k) (IsotropicNormalFiber S w)
  smoothBundle : letI := topology; letI := fiberBundle; letI := vectorBundle
    ContMDiffVectorBundle ∞ (KernelModel k) (IsotropicNormalFiber S w) 𝓘(ℝ,F)
  smooth_iff_locally_lifts : letI := topology; letI := fiberBundle
    ∀ (s : (p : N) → IsotropicNormalFiber S w p) (V : Opens N),
      ContMDiffOn 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) ∞
          (fun x ↦ (⟨x, s x⟩ : NormalTotal S w k)) V ↔
        ∀ p ∈ V, ∃ (U : Opens N), p ∈ U ∧ (U : Set N) ⊆ V ∧ ∃ u : (x : N) → NormalOrthogonal S w x,
          ContMDiffOn 𝓘(ℝ,F) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
            (fun x ↦ (⟨S.inclusion x, (u x).val⟩ : TangentBundle 𝓘(ℝ,E) M)) U ∧
          ∀ x ∈ U, NormalClass S w x (u x) = s x

/-- Source-side neighborhood equivalence over the identity of the base. -/
def IsotropicNeighborhoodEquivalent
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (S' : ClosedSubmanifold F N E' M') (w' : SymplecticForm E' M') : Prop :=
  ∃ e : OpenPartialHomeomorph M M',
    range S.inclusion ⊆ e.source ∧ range S'.inclusion ⊆ e.target ∧
    (∀ p : N, e (S.inclusion p) = S'.inclusion p) ∧
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E') ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ,E') 𝓘(ℝ,E) ∞ e.symm e.target ∧
    ∀ p ∈ e.source, (Form.pullback (E := E) e w'.form : Form E M 2) p = w.form p

/-- Genuine fiberwise linear equivalences, smooth in both directions on
the total spaces, preserving the symplectic pairing on subquotient
classes (written on representatives, so no independent pairing may be
supplied). -/
def IsotropicNormalBundlesEquivalent
    {S : ClosedSubmanifold F N E M} {w : SymplecticForm E M}
    {S' : ClosedSubmanifold F N E' M'} {w' : SymplecticForm E' M'}
    {k k' : ℕ} (B : IsotropicNormalBundle S w k) (B' : IsotropicNormalBundle S' w' k') : Prop :=
  letI := B.topology
  letI := B.fiberBundle
  letI := B'.topology
  letI := B'.fiberBundle
  ∃ e : ∀ p, IsotropicNormalFiber S w p ≃ₗ[ℝ] IsotropicNormalFiber S' w' p,
    ContMDiff (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k')) ∞
      (fun z : NormalTotal S w k ↦ (⟨z.proj, e z.proj z.snd⟩ : NormalTotal S' w' k')) ∧
    ContMDiff (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k')) (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) ∞
      (fun z : NormalTotal S' w' k' ↦ (⟨z.proj, (e z.proj).symm z.snd⟩ : NormalTotal S w k)) ∧
    ∀ (p : N) (u v : NormalOrthogonal S w p) (u' v' : NormalOrthogonal S' w' p),
      e p (NormalClass S w p u) = NormalClass S' w' p u' →
      e p (NormalClass S w p v) = NormalClass S' w' p v' →
        Form.eval₂ w.form (S.inclusion p) u.val v.val =
          Form.eval₂ w'.form (S'.inclusion p) u'.val v'.val

/-- Existence of the compatible smooth normal bundle, separately from
the equivalence criterion. -/
def isotropicNormalBundleExistenceStatement (S : ClosedSubmanifold F N E M)
    (w : SymplecticForm E M) : Prop :=
  IsIsotropicEmbedding S w → ∃ k : ℕ, Nonempty (IsotropicNormalBundle S w k)

/-- The two directions of the neighborhood equivalence criterion. -/
def weinsteinIsotropicNeighborhoodStatement
    {S : ClosedSubmanifold F N E M} {w : SymplecticForm E M}
    {S' : ClosedSubmanifold F N E' M'} {w' : SymplecticForm E' M'}
    {k k' : ℕ} (B : IsotropicNormalBundle S w k) (B' : IsotropicNormalBundle S' w' k') :
    Prop :=
  IsIsotropicEmbedding S w → IsIsotropicEmbedding S' w' →
    (IsotropicNeighborhoodEquivalent S w S' w' ↔ IsotropicNormalBundlesEquivalent B B')

section Realization

variable {k : ℕ} {V : N → Type u}
  [∀ p, TopologicalSpace (V p)]
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
  [TopologicalSpace (Bundle.TotalSpace (KernelModel k) V)]
  [FiberBundle (KernelModel k) V] [VectorBundle ℝ (KernelModel k) V]
  [ContMDiffVectorBundle ∞ (KernelModel k) V 𝓘(ℝ,F)]

/-- A smooth external fiber pairing, tested by smooth pairs of local sections. -/
def IsSmoothSymplecticBundlePairing (β : ∀ p, LinearMap.BilinForm ℝ (V p)) : Prop :=
  (∀ p, (β p).IsAlt ∧ (β p).Nondegenerate) ∧
  ∀ (U : Opens N) (s t : (p : N) → V p),
    ContMDiffOn 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) ∞
      (fun x ↦ (⟨x, s x⟩ : Bundle.TotalSpace (KernelModel k) V)) U →
    ContMDiffOn 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) ∞
      (fun x ↦ (⟨x, t x⟩ : Bundle.TotalSpace (KernelModel k) V)) U →
    ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ (fun x ↦ β x (s x) (t x)) U

/-- The surjectivity clause of Weinstein's classification, for every
smooth symplectic vector bundle over the given base, with an unrestricted
ambient manifold of the appropriate dimension. -/
def weinsteinIsotropicRealizationStatement (β : ∀ p, LinearMap.BilinForm ℝ (V p)) : Prop :=
  IsSmoothSymplecticBundlePairing (F := F) (k := k) β →
  let A := (F × F) × KernelModel k
  ∃ (P : Type (max u v)) (T : TopologicalSpace P),
    letI := T
    ∃ C : ChartedSpace A P, letI := C
      ∃ H : IsManifold 𝓘(ℝ,A) ∞ P, letI := H
      ∃ (S : ClosedSubmanifold F N A P) (w : SymplecticForm A P)
        (B : IsotropicNormalBundle S w k),
        IsIsotropicEmbedding S w ∧
        letI := B.topology
        letI := B.fiberBundle
        ∃ e : ∀ p, IsotropicNormalFiber S w p ≃ₗ[ℝ] V p,
          ContMDiff (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) ∞
            (fun z : NormalTotal S w k ↦
              (⟨z.proj, e z.proj z.snd⟩ : Bundle.TotalSpace (KernelModel k) V)) ∧
          ContMDiff (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) (𝓘(ℝ,F).prod 𝓘(ℝ,KernelModel k)) ∞
            (fun z : Bundle.TotalSpace (KernelModel k) V ↦
              (⟨z.proj, (e z.proj).symm z.snd⟩ : NormalTotal S w k)) ∧
          ∀ (p : N) (a b : NormalOrthogonal S w p),
            Form.eval₂ w.form (S.inclusion p) a.val b.val =
              β p (e p (NormalClass S w p a)) (e p (NormalClass S w p b))

end Realization

#print axioms isotropicNormalBundleExistenceStatement
#print axioms weinsteinIsotropicNeighborhoodStatement
#print axioms weinsteinIsotropicRealizationStatement

end CannasHarness.Smooth.Ch09EmbeddingTypes
