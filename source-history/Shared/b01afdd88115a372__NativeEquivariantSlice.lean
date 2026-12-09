import CannasHarness.NativeInvariantMetric
import CannasHarness.NativeSliceComplement

noncomputable section
open LinearMap (BilinForm)
open scoped InnerProductSpace
namespace CannasHarness.NativeEquivariantSlice
open NativeInvariantMetric NativeTangentSlice NativeSliceComplement NativeOrbitPairing
  NativeTransverseShear

variable {V : Type*}

/-- Turn the invariant bilinear form into a usable real inner product core,
without asserting that it gives the same norm as the starting metric. -/
@[implicit_reducible]
def coreOfForm [AddCommGroup V] [Module ℝ V]
    (b : BilinForm ℝ V) (hs : ∀ u v, b u v = b v u)
    (hp : ∀ u ≠ 0, 0 < b u u) : InnerProductSpace.Core ℝ V where
  inner := fun u v => b u v
  conj_inner_symm u v := hs v u
  re_inner_nonneg u := by
    change 0 ≤ b u u
    by_cases h : u = 0
    · subst u
      simp
    · exact (hp _ h).le
  add_left u v w := by simp
  smul_left u v a := by
    change b (a • u) v = a * b u v
    simp
  definite u hu := by
    by_contra h
    exact (ne_of_gt (hp _ h)) hu

def isometryOfCore [AddCommGroup V] [Module ℝ V] (c : InnerProductSpace.Core ℝ V)
    (e : V ≃ₗ[ℝ] V) (he : ∀ u v, c.inner (e u) (e v) = c.inner u v) :
    letI : NormedAddCommGroup V := c.toNormedAddCommGroup
    V ≃ₗᵢ[ℝ] V := by
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  refine ⟨e, ?_⟩
  intro u
  change Real.sqrt (c.inner (e u) (e u)) = Real.sqrt (c.inner u u)
  rw [he]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_equivariant_symplectic_slice (ρ : G →* (V ≃ₗ[ℝ] V))
    (hc : ∀ v : V, Continuous (fun g : G => ρ g v)) (B : BilinForm ℝ V)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (L : Submodule ℝ V) (hL : L ≤ B.orthogonal L)
    (hB : ∀ (g : G) u v, B (ρ g u) (ρ g v) = B u v)
    (hrL : ∀ (g : G) v, ρ g v ∈ L ↔ v ∈ L) :
    ∃ (W T : Submodule ℝ V),
      L ⊔ W = B.orthogonal L ∧ Disjoint L W ∧ (B.restrict W).Nondegenerate ∧
      IsCompl T (B.orthogonal L) ∧ T ≤ B.orthogonal T ∧ T ≤ B.orthogonal W ∧
      (∀ (g : G) v, v ∈ W → ρ g v ∈ W) ∧
      (∀ (g : G) v, v ∈ T → ρ g v ∈ T) := by
  obtain ⟨b, hs, hp, hi⟩ := exists_invariant_metric ρ hc
  let c := coreOfForm b hs hp
  let modV : Module ℝ V := inferInstance
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : Module ℝ V := modV
  letI : InnerProductSpace.Core ℝ V := c
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let e (g : G) : V ≃ₗᵢ[ℝ] V := isometryOfCore c (ρ g) (hi g)
  let W := tangentSlice B L
  let A := transverse B L
  let P := perfectPairing B hn L A (transverse_isCompl B ha hn L hL)
  let T := (shear B L A P).range
  refine ⟨W,T,orbit_sup_slice B L hL,orbit_disjoint_slice B L,
    slice_nondegenerate B ha hn L hL,shear_range_isCompl B L A _ P hL
      (transverse_isCompl B ha hn L hL), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y,rfl⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact shear_isotropic B ha L A hL P
      (perfectPairing_apply B hn L A (transverse_isCompl B ha hn L hL)) x y
  · rintro _ ⟨x,rfl⟩
    exact shear_preserves_slice_orthogonality B L A _ (orbit_le_slice_orthogonal B ha L)
      inf_le_right P x
  · exact fun g v hv => slice_mapsTo B L (e g) (hB g) (hrL g) (v := v) hv
  · rintro g _ ⟨x,rfl⟩
    let ex : A := ⟨e g x.val, transverse_invariant B L (e g) (hB g) (hrL g) _ x.property⟩
    exact ⟨ex, (correctedShear_equivariant B ha hn L hL (e g) (hB g) (hrL g) x).symm⟩
end CannasHarness.NativeEquivariantSlice
