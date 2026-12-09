import CannasHarness.NativeTangentSlice
import CannasHarness.NativeOrbitPairing

noncomputable section
open LinearMap (BilinForm)
open scoped InnerProductSpace
namespace CannasHarness.NativeSliceComplement
open NativeTangentSlice NativeOrbitPairing NativeTransverseShear
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def transverse (B : BilinForm ℝ V) (L : Submodule ℝ V) : Submodule ℝ V :=
  Lᗮ ⊓ B.orthogonal (tangentSlice B L)

theorem orbit_le_slice_orthogonal (B : BilinForm ℝ V) (ha : B.IsAlt) (L : Submodule ℝ V) :
    L ≤ B.orthogonal (tangentSlice B L) := by
  intro l hl w hw
  exact ha.isRefl l w (hw.1 l hl)

theorem transverse_invariant (B : BilinForm ℝ V) (L : Submodule ℝ V)
    (e : V ≃ₗᵢ[ℝ] V) (hB : ∀ u v, B (e u) (e v) = B u v)
    (hL : ∀ v, e v ∈ L ↔ v ∈ L) :
    ∀ v ∈ transverse B L, e v ∈ transverse B L := by
  intro v hv
  have hBs (a b : V) : B (e.symm a) (e.symm b) = B a b := by
    simpa using (hB (e.symm a) (e.symm b)).symm
  have hLs (a : V) : e.symm a ∈ L ↔ a ∈ L := by
    simpa using (hL (e.symm a)).symm
  refine ⟨(L.mem_orthogonal _).2 ?_, ?_⟩
  · intro l hl
    rw [← e.apply_symm_apply l,e.inner_map_map]
    exact (L.mem_orthogonal _).1 hv.1 _ ((hLs _).2 hl)
  · intro w hw
    change B w (e v) = 0
    rw [← e.apply_symm_apply w,hB]
    exact hv.2 _ (slice_mapsTo B L e.symm hBs hLs hw)

variable [FiniteDimensional ℝ V]

theorem kernel_inf_slice_orthogonal (B : BilinForm ℝ V) (ha : B.IsAlt)
    (hn : B.Nondegenerate) (L : Submodule ℝ V) (hL : L ≤ B.orthogonal L) :
    B.orthogonal L ⊓ B.orthogonal (tangentSlice B L) = L := by
  let W := tangentSlice B L
  have hW : IsCompl W (B.orthogonal W) :=
    B.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl (slice_nondegenerate B ha hn L hL)
  rw [← orbit_sup_slice B L hL, sup_inf_assoc_of_le _ (orbit_le_slice_orthogonal B ha L),
    hW.inf_eq_bot, sup_bot_eq]

theorem transverse_isCompl (B : BilinForm ℝ V) (ha : B.IsAlt)
    (hn : B.Nondegenerate) (L : Submodule ℝ V) (hL : L ≤ B.orthogonal L) :
    IsCompl (transverse B L) (B.orthogonal L) := by
  let W := tangentSlice B L
  let K := B.orthogonal L
  let S := B.orthogonal W
  have hW : IsCompl W S :=
    B.isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl (slice_nondegenerate B ha hn L hL)
  have hKS : K ⊓ S = L := kernel_inf_slice_orthogonal B ha hn L hL
  have hLS : L ≤ S := orbit_le_slice_orthogonal B ha L
  have hsplit : L ⊔ transverse B L = S := by
    change L ⊔ (Lᗮ ⊓ S) = S
    rw [← sup_inf_assoc_of_le _ hLS, L.isCompl_orthogonal.sup_eq_top, top_inf_eq]
  refine IsCompl.of_eq ?_ ?_
  · change (Lᗮ ⊓ S) ⊓ K = ⊥
    rw [inf_assoc, inf_comm S K, hKS, inf_comm, L.isCompl_orthogonal.inf_eq_bot]
  · have htop : K ⊔ S = ⊤ :=
      top_unique (hW.sup_eq_top ▸ sup_le_sup_right (show W ≤ K from inf_le_left) S)
    change transverse B L ⊔ K = ⊤
    calc
      transverse B L ⊔ K = (L ⊔ transverse B L) ⊔ K := by
        rw [sup_assoc, sup_comm (transverse B L) K, ← sup_assoc, sup_of_le_right hL]
      _ = ⊤ := by rw [hsplit, sup_comm, htop]

theorem exists_isotropic_slice_orthogonal_complement (B : BilinForm ℝ V) (ha : B.IsAlt)
    (hn : B.Nondegenerate) (L : Submodule ℝ V) (hL : L ≤ B.orthogonal L) :
    ∃ T : Submodule ℝ V, IsCompl T (B.orthogonal L) ∧
      T ≤ B.orthogonal T ∧ T ≤ B.orthogonal (tangentSlice B L) := by
  let A := transverse B L
  have hA := transverse_isCompl B ha hn L hL
  let P := perfectPairing B hn L A hA
  let R := shear B L A P
  refine ⟨R.range,shear_range_isCompl B L A _ P hL hA, ?_, ?_⟩
  · rintro _ ⟨y,rfl⟩
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    rintro _ ⟨x,rfl⟩
    exact shear_isotropic B ha L A hL P (perfectPairing_apply B hn L A hA) x y
  · rintro _ ⟨x,rfl⟩
    exact shear_preserves_slice_orthogonality B L A _ (orbit_le_slice_orthogonal B ha L)
      inf_le_right P x

/-- The correction is natural under each linear isometry preserving both
the symplectic form and the orbit subspace. -/
theorem correctedShear_equivariant (B : BilinForm ℝ V) (ha : B.IsAlt)
    (hn : B.Nondegenerate) (L : Submodule ℝ V) (hL : L ≤ B.orthogonal L)
    (e : V ≃ₗᵢ[ℝ] V) (he : ∀ u v, B (e u) (e v) = B u v)
    (heL : ∀ v, e v ∈ L ↔ v ∈ L) (x : transverse B L) :
    let A := transverse B L
    let P := perfectPairing B hn L A (transverse_isCompl B ha hn L hL)
    let ex : A := ⟨e x.val, transverse_invariant B L e he heL _ x.property⟩
    e (shear B L A P x) = shear B L A P ex := by
  dsimp only
  let A := transverse B L
  let P := perfectPairing B hn L A (transverse_isCompl B ha hn L hL)
  let ex : A := ⟨e x.val, transverse_invariant B L e he heL _ x.property⟩
  let a := correction B L A P x
  let b := correction B L A P ex
  let ea : L := ⟨e a.val, (heL _).2 a.property⟩
  have h : ea = b := by
    apply P.injective
    ext y
    rw [perfectPairing_apply, perfectPairing_apply]
    have hes (u v : V) : B (e.symm u) (e.symm v) = B u v := by
      simpa using (he (e.symm u) (e.symm v)).symm
    have hesL (u : V) : e.symm u ∈ L ↔ u ∈ L := by
      simpa using (heL (e.symm u)).symm
    let z : A := ⟨e.symm y.val, transverse_invariant B L e.symm hes hesL _ y.property⟩
    have hz : e z.val = y.val := e.apply_symm_apply _
    change B (e a.val) y.val = B b.val y.val
    rw [correction_pairing B L A P (perfectPairing_apply B hn L A _) ex y]
    rw [← hz, he, correction_pairing B L A P (perfectPairing_apply B hn L A _) x z]
    change -(1/2 : ℝ) * B x.val z.val = -(1/2 : ℝ) * B (e x.val) (e z.val)
    rw [he]
  change e (x.val + a.val) = e x.val + b.val
  rw [map_add, show e a.val = b.val from congrArg Subtype.val h]

end CannasHarness.NativeSliceComplement
