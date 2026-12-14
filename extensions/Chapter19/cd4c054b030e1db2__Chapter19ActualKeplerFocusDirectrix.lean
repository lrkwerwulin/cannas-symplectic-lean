import CannasHarness.Chapter19ActualKeplerRungeLenzConservation

/-! Literal Euclidean focus and directrix on the true conserved plane
of the noncollision inverse-square trajectory. Only containment of
the given orbit is asserted, not the whole conic or a period. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

noncomputable section
open Function Set
open scoped BigOperators InnerProductSpace
namespace CannasHarness.Chapter19ActualKeplerRungeLenz
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum
  Chapter19ActualKeplerRadialEnergy

/-- The affine line is a set of actual vectors in the same orbit plane. -/
def actualKeplerDirectrix (L u : Position) (c : ℝ) : Set Position :=
  {y | y ∈ orbitPlane L ∧ ⟪u,y⟫_ℝ = c}

def actualKeplerDirectrixReadout (L u : Position) : orbitPlane L →ₗ[ℝ] ℝ :=
  (dotMap u).toLinearMap.comp (orbitPlane L).subtype

private theorem unit_inner_self {u : Position} (hu : ‖u‖ = 1) :
    ⟪u,u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]

/-- This is a nonempty translates-of-a-line description, with the
actual one-dimensional direction inside the fixed orbit plane. -/
theorem actualKeplerDirectrix_is_affine_line {L u : Position}
    (hL : L ≠ 0) (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) (c : ℝ) :
    let R := actualKeplerDirectrixReadout L u
    Module.finrank ℝ R.ker = 1 ∧
      actualKeplerDirectrix L u c = Set.range (fun z : R.ker => c • u + ((z.1 : orbitPlane L) : Position)) := by
  let P := orbitPlane L
  let R := actualKeplerDirectrixReadout L u
  have hunit := unit_inner_self hu
  have hs : Surjective R := by
    intro a
    refine ⟨⟨a • u,P.smul_mem a huP⟩,?_⟩
    change dotMap u (a • u) = a
    rw [dotMap_eq_inner,real_inner_smul_right,hunit,mul_one]
  have hdim := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hs,finrank_top,Module.finrank_self,orbitPlane_finrank_two hL] at hdim
  have hline : Module.finrank ℝ R.ker = 1 :=
    Nat.add_left_cancel (show 1 + Module.finrank ℝ R.ker = 1+1 from hdim)
  refine ⟨hline,?_⟩
  ext y
  constructor
  · rintro ⟨hyP,hy⟩
    let z : P := ⟨y-c • u,P.sub_mem hyP (P.smul_mem c huP)⟩
    have hz : z ∈ R.ker := by
      change dotMap u (y-c • u) = 0
      rw [dotMap_eq_inner,inner_sub_right,real_inner_smul_right,hunit,mul_one,hy,sub_self]
    refine ⟨⟨z,hz⟩,?_⟩
    change c • u + (y-c • u) = y
    abel
  · rintro ⟨z,rfl⟩
    have hz : dotMap u ((z.1 : orbitPlane L) : Position) = 0 := z.2
    rw [dotMap_eq_inner] at hz
    refine ⟨P.add_mem (P.smul_mem c huP) z.1.2,?_⟩
    rw [inner_add_right,real_inner_smul_right,hunit,mul_one,hz,add_zero]

/-- The orthogonal foot on the same affine line. -/
def actualKeplerDirectrixFoot (u : Position) (c : ℝ) (x : Position) : Position :=
  x + (c-⟪u,x⟫_ℝ) • u

/-- The formula is genuine Euclidean minimization over the actual
directrix, not only an equation for a coordinate signed distance. -/
theorem actualKeplerDirectrixFoot_is_nearest {L u x : Position}
    (huP : u ∈ orbitPlane L) (hu : ‖u‖ = 1) (hx : x ∈ orbitPlane L) (c : ℝ) :
    let y₀ := actualKeplerDirectrixFoot u c x
    y₀ ∈ actualKeplerDirectrix L u c ∧ dist y₀ x = |c-⟪u,x⟫_ℝ| ∧
      ∀ y ∈ actualKeplerDirectrix L u c, dist y₀ x ≤ dist y x := by
  let y₀ := actualKeplerDirectrixFoot u c x
  have hy : y₀ ∈ actualKeplerDirectrix L u c := by
    refine ⟨(orbitPlane L).add_mem hx ((orbitPlane L).smul_mem _ huP),?_⟩
    change ⟪u,x + (c-⟪u,x⟫_ℝ) • u⟫_ℝ = c
    rw [inner_add_right,real_inner_smul_right,unit_inner_self hu,mul_one]
    ring
  have hd : dist y₀ x = |c-⟪u,x⟫_ℝ| := by
    have hz : y₀-x = (c-⟪u,x⟫_ℝ) • u := by
      unfold y₀ actualKeplerDirectrixFoot
      abel
    rw [dist_eq_norm,hz,norm_smul,Real.norm_eq_abs,hu,mul_one]
  refine ⟨hy,hd,?_⟩
  intro y hy'
  have hi : ⟪u,y⟫_ℝ = c := hy'.2
  have hineq := abs_real_inner_le_norm u (y-x)
  rw [inner_sub_right,hi,hu,one_mul] at hineq
  rw [hd,dist_eq_norm]
  exact hineq

theorem actualKeplerEccentricityVector_mem_plane (m κ : ℝ) (q p : Position) :
    actualKeplerEccentricityVector m κ q p ∈ orbitPlane (angularMomentum q p) := by
  rw [orbitPlane_membership,actualKeplerEccentricityVector,real_inner_smul_right,
    actualRungeLenz_perpendicular_normal,mul_zero]

/-- Nonzero eccentricity gives a genuine affine directrix in the same
plane; the original path satisfies the focal-distance equation and
lies on the correct signed side, including in the hyperbolic case. -/
theorem actualKepler_focus_directrix_on_trajectory {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (he : 0 < actualKeplerEccentricity m κ (q t₀) (p t₀)) :
    let L := angularMomentum (q t₀) (p t₀)
    let e := actualKeplerEccentricity m κ (q t₀) (p t₀)
    let u := e⁻¹ • actualKeplerEccentricityVector m κ (q t₀) (p t₀)
    let c := actualKeplerSemilatus m κ L/e
    0 < c ∧ ‖u‖ = 1 ∧ Module.finrank ℝ (actualKeplerDirectrixReadout L u).ker = 1 ∧
      ∀ t ∈ s,
        let y₀ := actualKeplerDirectrixFoot u c (q t)
        q t ∈ orbitPlane L ∧ y₀ ∈ actualKeplerDirectrix L u c ∧
          ⟪u,q t⟫_ℝ < c ∧
          ‖q t‖ = e * dist y₀ (q t) ∧
          ∀ y ∈ actualKeplerDirectrix L u c, dist y₀ (q t) ≤ dist y (q t) := by
  let L := angularMomentum (q t₀) (p t₀)
  let E := actualKeplerEccentricityVector m κ (q t₀) (p t₀)
  let e := actualKeplerEccentricity m κ (q t₀) (p t₀)
  let u := e⁻¹ • E
  let b := actualKeplerSemilatus m κ L
  let c := b/e
  have hE : ‖E‖ = e := rfl
  have heu : 0 < e := he
  have hu : ‖u‖ = 1 := by
    change ‖e⁻¹ • E‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 heu),hE,inv_mul_cancel₀ heu.ne']
  have huP : u ∈ orbitPlane L := (orbitPlane L).smul_mem _ (actualKeplerEccentricityVector_mem_plane _ _ _ _)
  have hP := actual_orbit_lies_in_fixed_plane h hs hc ht₀ hL
  have hK : 0 < -(m*κ) := neg_pos.mpr (mul_neg_of_pos_of_neg h.mass_pos hκ)
  have hcpos : 0 < c := div_pos (div_pos (pow_pos (norm_pos_iff.mpr hL) 2) hK) heu
  refine ⟨hcpos,hu,(actualKeplerDirectrix_is_affine_line hL huP hu c).1,?_⟩
  intro t ht
  have hx := (hP.2 t ht).1
  have hf : ‖q t‖ + ⟪E,q t⟫_ℝ = b := actualKeplerFocus_relation h hκ hs hc ht ht₀
  have hnorm : 0 < ‖q t‖ := norm_pos_iff.mpr (h.avoids_collision t ht)
  have hmul : e * (c-⟪u,q t⟫_ℝ) = ‖q t‖ := by
    change e * (b/e - ⟪e⁻¹ • E,q t⟫_ℝ) = ‖q t‖
    rw [real_inner_smul_left,mul_sub,mul_div_cancel₀ _ heu.ne',← mul_assoc,mul_inv_cancel₀ heu.ne',one_mul]
    linarith only [hf]
  have hmulpos : 0 < e * (c-⟪u,q t⟫_ℝ) := by rw [hmul]; exact hnorm
  have hside : 0 < c-⟪u,q t⟫_ℝ := (mul_pos_iff_of_pos_left heu).1 hmulpos
  have hfoot := actualKeplerDirectrixFoot_is_nearest huP hu hx c
  refine ⟨hx,hfoot.1,sub_pos.mp hside,?_,hfoot.2.2⟩
  rw [hfoot.2.1,abs_of_pos hside]
  exact hmul.symm

/-- The zero-eccentricity case is the actual centered circle in
the conserved plane, so a unit directrix normal is not introduced. -/
theorem actualKepler_circle_of_zero_eccentricity {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (he : actualKeplerEccentricity m κ (q t₀) (p t₀) = 0) :
    let L := angularMomentum (q t₀) (p t₀)
    let b := actualKeplerSemilatus m κ L
    0 < b ∧ Module.finrank ℝ (orbitPlane L) = 2 ∧
      ∀ t ∈ s, q t ∈ orbitPlane L ∧ ‖q t‖ = b := by
  let L := angularMomentum (q t₀) (p t₀)
  have hK : 0 < -(m*κ) := neg_pos.mpr (mul_neg_of_pos_of_neg h.mass_pos hκ)
  have hb : 0 < actualKeplerSemilatus m κ L :=
    div_pos (pow_pos (norm_pos_iff.mpr hL) 2) hK
  have hP := actual_orbit_lies_in_fixed_plane h hs hc ht₀ hL
  have hzero : actualKeplerEccentricityVector m κ (q t₀) (p t₀) = 0 := norm_eq_zero.mp he
  refine ⟨hb,hP.1,?_⟩
  intro t ht
  refine ⟨(hP.2 t ht).1,?_⟩
  have hf := actualKeplerFocus_relation h hκ hs hc ht ht₀
  rw [hzero,inner_zero_left,add_zero] at hf
  exact hf

/-- Eccentricity distinguishes the three possible energy signs in
the nonzero-angular-momentum case. No traversal of a conic is inferred. -/
theorem actualKepler_energy_sign_classifies_eccentricity {m κ : ℝ}
    (hm : 0 < m) (hκ : κ < 0) {q : Position} (hq : q ≠ 0) (p : Position)
    (hL : angularMomentum q p ≠ 0) :
    let E := phaseEnergy m κ (q,p)
    let e := actualKeplerEccentricity m κ q p
    (E < 0 ↔ e < 1) ∧ (E = 0 ↔ e = 1) ∧ (0 < E ↔ 1 < e) := by
  let E := phaseEnergy m κ (q,p)
  let e := actualKeplerEccentricity m κ q p
  let δ := (2*m*‖angularMomentum q p‖^2)/(m*κ)^2
  have he : 0 ≤ e := norm_nonneg _
  have hp : 0 < e+1 := by linarith
  have hK : 0 < -(m*κ) := neg_pos.mpr (mul_neg_of_pos_of_neg hm hκ)
  have hD : 0 < (m*κ)^2 := by
    have h := pow_pos hK 2
    rw [neg_sq] at h
    exact h
  have hd : 0 < δ := div_pos
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hm) (pow_pos (norm_pos_iff.mpr hL) 2)) hD
  have hsq : e^2 = 1+δ*E := calc
    _ = 1 + 2*m*E*‖angularMomentum q p‖^2/(m*κ)^2 :=
      actualKeplerEccentricity_sq hm.ne' hκ.ne hq p
    _ = _ := by dsimp [δ]; ring
  have hfactor : (e-1)*(e+1) = δ*E := by nlinarith only [hsq]
  have hnegL : (e-1)*(e+1)<0 ↔ e-1<0 := by
    have h : ((e-1)*(e+1)<(0:ℝ)*(e+1)) ↔ e-1<0 := mul_lt_mul_iff_of_pos_right hp
    simpa only [zero_mul] using h
  have hnegR : δ*E<0 ↔ E<0 := by
    have h : (δ*E<δ*(0:ℝ)) ↔ E<0 := mul_lt_mul_iff_of_pos_left hd
    simpa only [mul_zero] using h
  refine ⟨?_,?_,?_⟩
  · rw [← hnegR,← hfactor,hnegL,sub_neg]
  · constructor
    · intro hzero
      change E = 0 at hzero
      rw [hzero,mul_zero] at hfactor
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hp.ne')
    · intro hzero
      change e = 1 at hzero
      rw [hzero,sub_self,zero_mul] at hfactor
      exact (mul_eq_zero.mp hfactor.symm).resolve_left hd.ne'
  · rw [← mul_pos_iff_of_pos_left hd,← hfactor,mul_pos_iff_of_pos_right hp,sub_pos]

#print axioms actualKeplerDirectrix_is_affine_line
#print axioms actualKeplerDirectrixFoot_is_nearest
#print axioms actualKeplerEccentricityVector_mem_plane
#print axioms actualKepler_focus_directrix_on_trajectory
#print axioms actualKepler_circle_of_zero_eccentricity
#print axioms actualKepler_energy_sign_classifies_eccentricity
end CannasHarness.Chapter19ActualKeplerRungeLenz
