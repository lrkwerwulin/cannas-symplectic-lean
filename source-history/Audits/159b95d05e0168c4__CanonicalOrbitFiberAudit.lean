import CannasHarness.Chapter28RawCanonicalOrbitFiber
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open LinearMap (BilinForm)
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28CanonicalOrbitCotangentFiber
open CannasHarness.Chapter28CanonicalTransverseMomentum
open CannasHarness.Chapter28ActualStabilizerCotangentModel
open CannasHarness.Chapter28RawCanonicalOrbitFiber

section GenericSignedModel
variable {V D : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup D] [Module ℝ D]
variable (B : BilinForm ℝ V) (ha : B.IsAlt) (hn : B.Nondegenerate)
  (L W T : Submodule ℝ V) (hLW : L ⊔ W = B.orthogonal L) (hDis : Disjoint L W)
  (hT : IsCompl T (B.orthogonal L))
--1. Symplectic pairing, not an arbitrary vector-space dual equivalence.
example (t : T) (l : L) : transverseDual B hn L T hT t l = B l.val t.val := transverseDual_apply B hn L T hT t l
--2. Exact signed symplectic pairing in the genuine canonical tangent model.
example (hTT : T ≤ B.orthogonal T) (hTW : T ≤ B.orthogonal W)
    (x y : (L × Module.Dual ℝ L) × W) :
    B (canonicalTangentEquiv B hn L W T hLW hDis hT x)
      (canonicalTangentEquiv B hn L W T hLW hDis hT y) =
      y.1.2 x.1.1 - x.1.2 y.1.1 + B x.2.val y.2.val :=
  canonicalTangentEquiv_pairing B ha hn L W T hLW hDis hT hTT hTW x y
--3. Literal annihilator range equality, not only an inclusion.
example (O : D →ₗ[ℝ] V) (T₀ : Submodule ℝ V) (hT₀ : IsCompl T₀ (B.orthogonal O.range)) :
    (transverseMomentum B hn O T₀ hT₀).range = O.ker.dualAnnihilator := transverseMomentum_range B hn O T₀ hT₀
--4. Genuine bijective momentum normal coordinate with the exact positive coefficient.
example (O : D →ₗ[ℝ] V) (T₀ : Submodule ℝ V) (hT₀ : IsCompl T₀ (B.orthogonal O.range))
    (t : T₀) (a : D) : (transverseMomentumEquiv B hn O T₀ hT₀ t).val a = B (O a) t.val :=
  transverseMomentumEquiv_actual B hn O T₀ hT₀ t a
end GenericSignedModel

section NativeActual
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M) (p : M) (omega : M → BilinForm ℝ E)
  (hn : (omega p).Nondegenerate)
  (F : ActualCanonicalOrbitFiber ψ p (omega p))
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
--5. Full actual H coordinate action, with no connected-component or H Lie-atlas premise.
example (h : ↥(ψ.stabilizer p))
    (x : (((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range ×
      Module.Dual ℝ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range) × F.W)) :
    stabilizerRepresentation ψ p h (coordinates F hn x) =
      coordinates F hn (x.1,⟨stabilizerRepresentation ψ p h x.2.val,F.slice_invariant h x.2⟩) :=
  coordinates_actual_H_equivariant F hn omega rfl homega h x
--6. Literal native original scalar momentum derivative in canonical transverse coordinate.
omit [IsMulCommutative G] in
example (Hμ : D → M → ℝ)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p v) (t : F.T) (a : D) :
    (momentumCoordinates F hn t).val a = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p t.val := momentumCoordinates_actual F hn Hμ hHam t a
end NativeActual

section RawOriginal
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable (ψ : SmoothAction D G E M) (p : M) (omega : M → BilinForm ℝ E)
  (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
  (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p)
  (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
  (hHam : ∀ (a : D) (v : E), omega p (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 a) v =
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p v)
--7. RAW original data: no W/T, invariant splitting, H-Lie atlas or coordinate equivalence supplied.
example : Nonempty (ActualCanonicalOrbitFiber ψ p (omega p)) :=
  exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHam
--8. RAW data actually produces the signed canonical model, full-H fixation and exact native momentum coefficient.
example : ∃ F : ActualCanonicalOrbitFiber ψ p (omega p),
    (∀ (x y : (((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range ×
      Module.Dual ℝ (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range) × F.W)),
      omega p (coordinates F hn x) (coordinates F hn y) = y.1.2 x.1.1 - x.1.2 y.1.1 + omega p x.2.val y.2.val) ∧
    (∀ (h : ↥(ψ.stabilizer p)) (t : F.T), stabilizerRepresentation ψ p h t.val = t.val) ∧
    (∀ (t : F.T) (a : D), (momentumCoordinates F hn t).val a = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (Hμ a) p t.val) := by
  obtain ⟨F⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHam
  exact ⟨F,coordinates_signed_pairing F hn ha,F.transverse_fixed,momentumCoordinates_actual F hn Hμ hHam⟩
end RawOriginal

#print axioms CannasHarness.Chapter28ActualStabilizerCotangentModel.actual_stabilizer_fixes_orbit
#print axioms CannasHarness.Chapter28ActualStabilizerCotangentModel.actual_stabilizer_fixes_transverse
#print axioms CannasHarness.Chapter28ActualStabilizerCotangentModel.actual_canonical_tangent_equivariant
#print axioms CannasHarness.Chapter28ActualStabilizerCotangentModel.actual_transverse_momentum_derivative
#print axioms CannasHarness.Chapter28CanonicalOrbitCotangentFiber.transverseDual_apply
#print axioms CannasHarness.Chapter28CanonicalOrbitCotangentFiber.canonicalTangentMap_bijective
#print axioms CannasHarness.Chapter28CanonicalOrbitCotangentFiber.canonicalTangentEquiv_actual
#print axioms CannasHarness.Chapter28CanonicalOrbitCotangentFiber.canonicalTangentEquiv_pairing
#print axioms CannasHarness.Chapter28CanonicalOrbitCotangentFiber.transverse_fixed_by_symplectic_operator
#print axioms CannasHarness.Chapter28CanonicalTransverseMomentum.transverseMomentum_apply
#print axioms CannasHarness.Chapter28CanonicalTransverseMomentum.transverseMomentum_injective
#print axioms CannasHarness.Chapter28CanonicalTransverseMomentum.transverseMomentum_range
#print axioms CannasHarness.Chapter28CanonicalTransverseMomentum.transverseMomentumEquiv_actual
#print axioms CannasHarness.Chapter28RawCanonicalOrbitFiber.coordinates_signed_pairing
#print axioms CannasHarness.Chapter28RawCanonicalOrbitFiber.momentumCoordinates_actual
#print axioms CannasHarness.Chapter28RawCanonicalOrbitFiber.coordinates_actual_H_equivariant
#print axioms CannasHarness.Chapter28RawCanonicalOrbitFiber.exists_raw_actual_canonical_orbit_fiber
