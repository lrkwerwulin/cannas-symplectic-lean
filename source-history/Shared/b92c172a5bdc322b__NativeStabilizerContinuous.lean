import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import CannasHarness.NativeStabilizerTangent
import CannasHarness.NativeEquivariantSlice

noncomputable section
open scoped Manifold ContDiff
open Bundle
namespace CannasHarness.NativeStabilizerContinuous
open NativeStabilizerTangent

section Continuity

variable {G M H F K P : Type*} [Group G] [MulAction G M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace K]
  (J : ModelWithCorners ℝ P K) [TopologicalSpace G] [ChartedSpace K G]
  (p : M)

local notation "V" => TangentSpace I p

theorem stabilizer_compact [CompactSpace G] [T2Space M]
    (hc : Continuous (fun g : G => g • p)) :
    CompactSpace ↥(MulAction.stabilizer G p) :=
  isCompact_iff_compactSpace.mp ((isClosed_eq hc continuous_const).isCompact)

variable [IsManifold I 1 M] [IsManifold J 1 G]
  (hs : ContMDiff (J.prod I) I 1 (fun q : G × M => q.1 • q.2))

include hs in
omit [IsManifold I 1 M] [IsManifold J 1 G] in
theorem slice_mdifferentiableAt (g : G) :
    MDifferentiableAt I I (fun x : M => g • x) p :=
  (hs.mdifferentiableAt (by simp)).comp p (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

include hs in
omit [IsManifold I 1 M] [IsManifold J 1 G] in
theorem tangentMap_action_vertical (g : G) (v : V) :
    tangentMap (J.prod I) I (fun q : G × M => q.1 • q.2)
      (⟨(g,p),(0,v)⟩ : TangentBundle (J.prod I) (G × M)) =
    (⟨g • p,mfderiv I I (fun x : M => g • x) p v⟩ : TangentBundle I M) := by
  have h := tangentMap_comp_at (I := I) (I' := J.prod I) (I'' := I)
    (g := fun q : G × M => q.1 • q.2) (f := fun x : M => (g,x))
    (⟨p,v⟩ : TangentBundle I M) (hs.mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [tangentMap_prod_right] at h
  exact h.symm

include hs in
theorem continuous_actionDerivative (v : V) :
    Continuous (fun g : ↥(MulAction.stabilizer G p) => actionDerivative I p g v) := by
  let e := equivTangentBundleProd J G I M
  let a (g : ↥(MulAction.stabilizer G p)) : TangentBundle (J.prod I) (G × M) :=
    e.symm ((⟨g.val,0⟩ : TangentBundle J G), (⟨p,v⟩ : TangentBundle I M))
  have ha : Continuous a := by
    refine (contMDiff_equivTangentBundleProd_symm (I := J) (I' := I) (n := 0)).continuous.comp ?_
    have hz : Continuous (fun g : G => (⟨g,0⟩ : TangentBundle J G)) :=
      Bundle.Trivialization.continuous_zeroSection ℝ
    exact (hz.comp continuous_subtype_val).prodMk continuous_const
  let b (g : ↥(MulAction.stabilizer G p)) : TangentBundle I M :=
    ⟨p,actionDerivative I p g v⟩
  have hb : Continuous b := by
    convert hs.continuous_tangentMap le_rfl |>.comp ha using 1
    funext g
    have hfix : g.val • p = p := g.property
    change b g = tangentMap (J.prod I) I (fun q : G × M => q.1 • q.2)
      (⟨(g.val,p),(0,v)⟩ : TangentBundle (J.prod I) (G × M))
    rw [tangentMap_action_vertical I J p hs]
    let m (x : M) : TangentBundle I M := ⟨x,actionDerivative I p g v⟩
    exact congrArg m hfix.symm
  exact (FiberBundle.totalSpaceMk_isEmbedding F (TangentSpace I) p).continuous_iff.2 hb

include hs in
theorem tangentRepresentation_orbit_continuous
    (hd : ∀ g : ↥(MulAction.stabilizer G p),
      MDifferentiableAt I I (fun x : M => g.val • x) p) (v : V) :
    Continuous (fun g : ↥(MulAction.stabilizer G p) => tangentRepresentation I p hd g v) :=
  continuous_actionDerivative I J p hs v


end Continuity

open MeasureTheory
open LinearMap (BilinForm)

variable {G M H F K P : Type*} [Group G] [MulAction G M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [TopologicalSpace H]
  (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace K]
  (J : ModelWithCorners ℝ P K) [TopologicalSpace G] [ChartedSpace K G]
  (p : M)

local notation "V" => TangentSpace I p

variable [IsManifold I 1 M] [IsManifold J 1 G]
  (hs : ContMDiff (J.prod I) I 1 (fun q : G × M => q.1 • q.2))

include hs in
/-- The verified compact-representation theorem now applies to the
actual stabilizer of a smooth Hamiltonian commutative group action. -/
theorem exists_stabilizer_equivariant_slice [CompactSpace G] [IsTopologicalGroup G]
    [IsMulCommutative G] [T2Space M] [FiniteDimensional ℝ F]
    (omega : ∀ x : M, BilinForm ℝ (TangentSpace I x))
    (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (v w : V),
      omega (g • p) (mfderiv I I (fun x : M => g • x) p v)
        (mfderiv I I (fun x : M => g • x) p w) = omega p v w)
    (Hμ : TangentSpace J (1 : G) → M → ℝ)
    (hdμ : ∀ a, MDifferentiableAt I (𝓘(ℝ, ℝ)) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (g • p) = Hμ a p)
    (hHam : ∀ (a : TangentSpace J (1 : G)) (v : V),
      omega p (mfderiv J I (fun g : G => g • p) (1 : G) a) v =
        mfderiv I (𝓘(ℝ, ℝ)) (Hμ a) p v) :
    let L := orbitTangent (G := G) I p J
    ∃ (W T : Submodule ℝ V),
      L ⊔ W = (omega p).orthogonal L ∧ Disjoint L W ∧ ((omega p).restrict W).Nondegenerate ∧
      IsCompl T ((omega p).orthogonal L) ∧ T ≤ (omega p).orthogonal T ∧ T ≤ (omega p).orthogonal W ∧
      (∀ (g : ↥(MulAction.stabilizer G p)) v, v ∈ W → actionDerivative I p g v ∈ W) ∧
      (∀ (g : ↥(MulAction.stabilizer G p)) v, v ∈ T → actionDerivative I p g v ∈ T) := by
  let L := orbitTangent (G := G) I p J
  let hd (g : ↥(MulAction.stabilizer G p)) := slice_mdifferentiableAt I J p hs g.val
  have ho : MDifferentiableAt J I (fun g : G => g • p) 1 :=
    (hs.mdifferentiableAt (by simp)).comp 1 (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  letI : CompactSpace ↥(MulAction.stabilizer G p) :=
    stabilizer_compact p (hs.continuous.comp (continuous_id.prodMk continuous_const))
  letI : MeasurableSpace ↥(MulAction.stabilizer G p) := borel _
  letI : BorelSpace ↥(MulAction.stabilizer G p) := ⟨rfl⟩
  letI : NormedAddCommGroup V := by change NormedAddCommGroup F; infer_instance
  letI : InnerProductSpace ℝ V := by change InnerProductSpace ℝ F; infer_instance
  letI fdim : FiniteDimensional ℝ V := by change FiniteDimensional ℝ F; infer_instance
  have hL : L ≤ (omega p).orthogonal L := by
    intro v hv
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro u hu
    exact orbitTangent_isotropic_of_invariant_momentum I p J (omega p) Hμ ho hdμ hinv hHam u v hu hv
  have hstab (g : ↥(MulAction.stabilizer G p)) (v : V) :
      tangentRepresentation I p hd g v ∈ L ↔ v ∈ L := by
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have hfix := tangentRepresentation_fixes_orbit I p hd J ho g⁻¹ hv
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at hfix
      change v = tangentRepresentation I p hd g v at hfix
      rwa [hfix]
    · exact (tangentRepresentation_fixes_orbit I p hd J ho g hv).symm ▸ hv
  exact @NativeEquivariantSlice.exists_equivariant_symplectic_slice
    V ↥(MulAction.stabilizer G p) _ _ _ _ _ _ _ _ fdim
    (tangentRepresentation I p hd) (tangentRepresentation_orbit_continuous I J p hs hd)
    (omega p) ha hn L hL (tangentRepresentation_preserves_form I p hd omega homega) hstab

end CannasHarness.NativeStabilizerContinuous
