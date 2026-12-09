import CannasHarness.CodexAIGCUnnumbered29Lemma293
import CannasHarness.CodexAIGCUnnumbered29Compactness

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set
variable {d n : ℕ}

/-- The book's residual torus map is a group homomorphism. -/
def ch29TorusProjectionHom (v : Fin d → Fin n → ℤ) :
    (Fin d → Circle) →* (Fin n → Circle) where
  toFun := torusProjection v
  map_one' := by
    funext j
    simp [torusProjection]
  map_mul' a b := by
    funext j
    simp [torusProjection, mul_zpow, Finset.prod_mul_distrib]

/-- Split the projected torus using one fixed vertex stabilizer, not a
point-dependent stabilizer at an arbitrary point of the zero level. -/
theorem ch29TorusProjection_has_stabilizerSection
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (z : Fin d → ℂ) (hz : z ∈ zeroLevel v bounds)
    (hy : ambientMoment bounds z ∈ (dualProjection v '' halfspacePolytope v bounds).extremePoints ℝ) :
    ∃ s : (Fin n → Circle) →* (Fin d → Circle),
      Function.RightInverse s (torusProjection v) ∧ ∀ b, diagonalAction (s b) z = z := by
  classical
  have h := ch29VertexStabilizerBijection v bounds hD hF z hz hy
  let H : Set (Fin d → Circle) := {a | diagonalAction a z = z}
  change BijOn (torusProjection v) H univ at h
  have hGet (b : Fin n → Circle) : ∃ a ∈ H, torusProjection v a = b :=
    h.2.2 (mem_univ b)
  choose s hsfix hsπ using hGet
  have hOne : (1 : Fin d → Circle) ∈ H :=
    (ch29DiagonalAction_eq_self_iff 1 z).2 fun _ _ ↦ rfl
  have hMul (a b : Fin d → Circle) (ha : a ∈ H) (hb : b ∈ H) : a * b ∈ H := by
    apply (ch29DiagonalAction_eq_self_iff (a * b) z).2
    intro i hi
    change a i * b i = 1
    rw [(ch29DiagonalAction_eq_self_iff a z).1 ha i hi,
      (ch29DiagonalAction_eq_self_iff b z).1 hb i hi, mul_one]
  refine ⟨{ toFun := s, map_one' := ?_, map_mul' := ?_ }, hsπ, hsfix⟩
  · exact h.2.1 (hsfix _) hOne ((hsπ 1).trans ((ch29TorusProjectionHom v).map_one).symm)
  · intro b c
    apply h.2.1 (hsfix _) (hMul _ _ (hsfix _) (hsfix _))
    exact (hsπ (b * c)).trans (by
      change b * c = ch29TorusProjectionHom v (s b * s c)
      rw [map_mul]
      exact congrArg₂ (· * ·) (hsπ b).symm (hsπ c).symm)

/-- At a point with no zero coordinate the stabilizer is trivial. Thus its
restriction cannot split a positive-dimensional residual torus. -/
theorem ch29No_stabilizerSection_of_nonzero_coordinates
    (v : Fin d → Fin n → ℤ) (z : Fin d → ℂ) (hn : 0 < n) (hnz : ∀ i, z i ≠ 0) :
    ¬ ∃ s : (Fin n → Circle) → (Fin d → Circle),
      Function.RightInverse s (torusProjection v) ∧ ∀ b, diagonalAction (s b) z = z := by
  rintro ⟨s,hs,hsfix⟩
  let b : Fin n → Circle := fun _ ↦ -1
  have hb : s b = 1 :=
    funext fun i ↦ (ch29DiagonalAction_eq_self_iff (s b) z).1 (hsfix b) i (hnz i)
  have hπ : torusProjection v (s b) = b := hs b
  rw [hb, show torusProjection v 1 = 1 from (ch29TorusProjectionHom v).map_one] at hπ
  have he := congrFun hπ ⟨0,hn⟩
  have hC := congrArg (fun u : Circle ↦ (u : ℂ)) he
  change (1 : ℂ) = -1 at hC
  norm_num at hC


/-- A strict point of the polytope gives a genuine zero-level point to
which the obstruction applies. -/
theorem ch29Exists_zeroLevel_without_stabilizerSection
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, dualProjection v x i < bounds i) :
    ∃ z ∈ zeroLevel v bounds,
      ¬ ∃ s : (Fin n → Circle) → (Fin d → Circle),
        Function.RightInverse s (torusProjection v) ∧ ∀ b, diagonalAction (s b) z = z := by
  have hIm : dualProjection v x ∈ ambientMoment bounds '' zeroLevel v bounds := by
    rw [ch29AmbientMoment_image_zeroLevel]
    exact ⟨x, fun i ↦ (hx i).le, rfl⟩
  obtain ⟨z,hz,hzπ⟩ := hIm
  refine ⟨z,hz,ch29No_stabilizerSection_of_nonzero_coordinates v z hn ?_⟩
  intro i hi
  exact (hx i).ne ((ch29Active_iff_zero_of_moment v bounds x z hzπ i).2 hi)


/-- A splitting at one chosen vertex supplies the direct product decomposition
of the whole acting torus. -/
def ch29TorusProductOfSection (v : Fin d → Fin n → ℤ)
    (s : (Fin n → Circle) →* (Fin d → Circle))
    (hs : Function.RightInverse s (torusProjection v)) :
    ((ch29TorusProjectionHom v).ker × (Fin n → Circle)) ≃* (Fin d → Circle) where
  toFun p := (p.1 : Fin d → Circle) * s p.2
  invFun a := (⟨a * (s (torusProjection v a))⁻¹, by
      change ch29TorusProjectionHom v (a * (s (torusProjection v a))⁻¹) = 1
      rw [map_mul, map_inv]
      have h := hs (torusProjection v a)
      change ch29TorusProjectionHom v (s (torusProjection v a)) = torusProjection v a at h
      rw [h]
      exact mul_inv_cancel _⟩, torusProjection v a)
  left_inv p := by
    have h₀ : ch29TorusProjectionHom v p.1 = 1 := p.1.2
    have h₁ : ch29TorusProjectionHom v (s p.2) = p.2 := hs p.2
    have hπ : torusProjection v ((p.1 : Fin d → Circle) * s p.2) = p.2 := by
      change ch29TorusProjectionHom v ((p.1 : Fin d → Circle) * s p.2) = p.2
      rw [map_mul, h₀, h₁, one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change (p.1 : Fin d → Circle) * s p.2 * (s (torusProjection v
        ((p.1 : Fin d → Circle) * s p.2)))⁻¹ = (p.1 : Fin d → Circle)
      rw [hπ, mul_inv_cancel_right]
    · exact hπ
  right_inv a := by
    change a * (s (torusProjection v a))⁻¹ * s (torusProjection v a) = a
    exact inv_mul_cancel_right _ _
  map_mul' a b := by
    change (a.1 : Fin d → Circle) * (b.1 : Fin d → Circle) * s (a.2 * b.2) =
      ((a.1 : Fin d → Circle) * s a.2) * ((b.1 : Fin d → Circle) * s b.2)
    rw [map_mul]
    ac_rfl


/-- The Delzant torus sequence splits: apply the vertex result at one
point chosen over an extreme point of the compact projected polytope. -/
theorem ch29TorusSequence_splits (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    ∃ s : (Fin n → Circle) →* (Fin d → Circle),
      Function.RightInverse s (torusProjection v) := by
  have hK : IsCompact (halfspacePolytope v bounds) := by
    obtain ⟨t,_,ht⟩ := hD.1
    rw [ht]
    exact t.finite_toSet.isCompact_convexHull ℝ
  have hne : (halfspacePolytope v bounds).Nonempty := by
    obtain ⟨t,⟨p,hp⟩,ht⟩ := hD.1
    rw [ht]
    exact ⟨p, subset_convexHull ℝ _ hp⟩
  obtain ⟨y,hy⟩ := (hK.image (ch29Continuous_dualProjection v)).extremePoints_nonempty
    (hne.image (dualProjection v))
  have hIm : y ∈ ambientMoment bounds '' zeroLevel v bounds := by
    rw [ch29AmbientMoment_image_zeroLevel]
    exact hy.1
  obtain ⟨z,hz,rfl⟩ := hIm
  obtain ⟨s,hs,_⟩ := ch29TorusProjection_has_stabilizerSection v bounds hD hF z hz hy
  exact ⟨s,hs⟩

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch29TorusProjection_has_stabilizerSection
#print axioms CannasHarness.Delzant.ch29No_stabilizerSection_of_nonzero_coordinates
#print axioms CannasHarness.Delzant.ch29Exists_zeroLevel_without_stabilizerSection
#print axioms CannasHarness.Delzant.ch29TorusProductOfSection
#print axioms CannasHarness.Delzant.ch29TorusSequence_splits
