import CannasHarness.NativeAbstractSupportingRows

set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Delzant

variable {n : ℕ}

/-- The original integral basis spans after scalar extension to ℝ. -/
theorem nativeAbstractEdgeBasis_span (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    Submodule.span ℝ (range fun i : Fin n ↦ fun j ↦ (b i j : ℝ)) = ⊤ := by
  classical
  let u (i : Fin n) : Fin n → ℝ := fun j ↦ (b i j : ℝ)
  let e := Pi.basisFun ℝ (Fin n)
  apply le_antisymm le_top
  rw [← e.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let w := Pi.basisFun ℤ (Fin n) i
  have hw : (∑ k, ((b.repr w k : ℤ) : ℝ) • u k) = e i := by
    funext j
    have hb := congrFun (b.sum_repr w) j
    have h := congrArg (fun m : ℤ ↦ (m : ℝ)) hb
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h ⊢
    rw [h]
    change ((Pi.basisFun ℤ (Fin n) i j : ℤ) : ℝ) = Pi.basisFun ℝ (Fin n) i j
    by_cases hij : j = i
    · subst j; simp
    · simp [Pi.basisFun_apply, Pi.single_eq_of_ne hij]
  rw [← hw]
  exact Submodule.sum_mem _ (fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩))

theorem nativeAbstractOutwardRow_expansion (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    f x = ∑ i, (-f (fun j ↦ (b i j : ℝ))) * nativeAbstractRowEval (nativeAbstractOutwardRow b i) x := by
  classical
  let u (i : Fin n) : Fin n → ℝ := fun j ↦ (b i j : ℝ)
  let g := ∑ i, (-f (u i)) • nativeAbstractRowEval (nativeAbstractOutwardRow b i)
  have he : Set.EqOn f g (range u) := by
    rintro _ ⟨j,rfl⟩
    change f (u j) = (∑ i, (-f (u i)) • nativeAbstractRowEval (nativeAbstractOutwardRow b i)) (u j)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, u, nativeAbstractOutwardRow_eval]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg (Ne.symm hij),mul_zero]
    · simp
  have hx : x ∈ Submodule.span ℝ (range u) := by
    rw [nativeAbstractEdgeBasis_span b]
    trivial
  simpa only [g, u, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using LinearMap.eqOn_span he hx

/-- Any choice of the Definition 28.1 bases at the actual extreme vertices
gives finitely many primitive integral inequalities describing the exact
abstract polytope. Repeated inequalities are allowed at this stage. -/
theorem nativeAbstractDelzant_fin_halfspaces {K : Set (Fin n → ℝ)} (hK : IsDelzant K) :
    ∃ (d : ℕ) (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ),
      K = halfspacePolytope v bounds ∧
      ∀ (i : Fin d) (k : ℤ), (∃ u : Fin n → ℤ, v i = k • u) → k = 1 ∨ k = -1 := by
  classical
  obtain ⟨⟨s,hs,rfl⟩,hb⟩ := hK
  let K := convexHull ℝ (s : Set (Fin n → ℝ))
  let V := K.extremePoints ℝ
  have hV : V.Finite := s.finite_toSet.subset extremePoints_convexHull_subset
  letI : Fintype V := hV.fintype
  have hchoice (p : V) := hb p.val p.property
  choose edges b he using hchoice
  let I := V × Fin n
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let r (i : I) := nativeAbstractOutwardRow (b i.1) i.2
  let c (i : I) := nativeAbstractRowEval (r i) i.1.val
  let v (i : Fin d) := r (e i)
  let bounds (i : Fin d) := c (e i)
  refine ⟨d,v,bounds,?_,?_⟩
  · have hdescr : K = {x | ∀ i : I, nativeAbstractRowEval (r i) x ≤ c i} := by
      ext x
      constructor
      · intro hx i
        exact nativeAbstractOutwardRow_supports s i.1.val i.1.property
          (edges i.1) (b i.1) (he i.1) i.2 x hx
      · intro hx
        by_contra hxK
        have hcompact : IsCompact K := s.finite_toSet.isCompact_convexHull ℝ
        have hconv : Convex ℝ K := convex_convexHull ℝ _
        obtain ⟨f, t, ht, htx⟩ := geometric_hahn_banach_closed_point hconv hcompact.isClosed hxK
        have hsK : K.Nonempty := (Finset.coe_nonempty.mpr hs).mono (subset_convexHull ℝ _)
        have hM : IsExposed ℝ K {y ∈ K | ∀ z ∈ K, f z ≤ f y} := fun _ ↦ ⟨f,rfl⟩
        obtain ⟨y,hy,hymax⟩ := hcompact.exists_isMaxOn hsK f.continuous.continuousOn
        obtain ⟨p,hp⟩ := (hM.isCompact hcompact).extremePoints_nonempty ⟨y,hy,hymax⟩
        let P : V := ⟨p,hM.isExtreme.extremePoints_subset_extremePoints hp⟩
        let B := b P
        have hcoef (j : Fin n) : 0 ≤ -f (fun k ↦ (B j k : ℝ)) := by
          apply neg_nonneg.mpr
          exact (nativeAbstractVertex_supporting_iff_edge_nonpos s p P.property
            (edges P) B (he P) f.toLinearMap).mp hp.1.2 j
        have hle : f x ≤ f p := by
          change f.toLinearMap x ≤ f.toLinearMap p
          rw [nativeAbstractOutwardRow_expansion B f.toLinearMap x,
            nativeAbstractOutwardRow_expansion B f.toLinearMap p]
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hx (P,i)) (hcoef i)
        exact (not_lt_of_ge hle) ((ht p hp.1.1).trans htx)
    change K = halfspacePolytope v bounds
    rw [hdescr]
    ext x
    constructor
    · intro hx i
      exact hx (e i)
    · intro hx i
      exact e.apply_symm_apply i ▸ hx (e.symm i)
  · intro i k hk
    exact nativeAbstractOutwardRow_primitive (b (e i).1) (e i).2 k hk

end CannasHarness.Delzant
