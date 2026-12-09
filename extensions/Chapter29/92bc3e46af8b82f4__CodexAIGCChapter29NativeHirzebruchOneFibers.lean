import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneIncidence

/-! The nonzero cases at both homogeneous pivots are included: the
incidence map is surjective and its fibers are exactly the literal
degree-one two-circle orbits. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open Set Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology
local notation "P₂" => HopfProjective 2
local notation "P₁" => HopfProjective 1
local notation "πₕ" => hopfProjectivization 1

theorem hirzOneSphereToIncidence_fiber_iff (z w : HirzSpheres) :
    hirzNormalizedOrbitRel 1 z w ↔ hirzOneSphereToIncidence z = hirzOneSphereToIncidence w := by
  rw [hirzNormalizedOrbitRel_iff]
  constructor
  · rintro ⟨g,hg⟩
    rw [← hg,hirzOneSphereToIncidence_scale]
  · intro h
    have hb0 : πₕ w.2 = πₕ z.2 :=
      (congrArg (fun p : HirzOneIncidence ↦ p.val.2) h).symm
    obtain ⟨b,hb⟩ := (hopfProjection_eq_iff_circleOrbit 1 _ _).1 hb0
    have hc0 : Projectivization.mk ℂ (hirzOneTriple z) (hirzOneTriple_ne_zero z) =
        Projectivization.mk ℂ (hirzOneTriple w) (hirzOneTriple_ne_zero w) :=
      congrArg (fun p : HirzOneIncidence ↦ p.val.1) h
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hc0
    let d := c * (b:ℂ)⁻¹
    have hd : d * (b:ℂ) = c := by
      dsimp [d]
      rw [mul_assoc,inv_mul_cancel₀ b.coe_ne_zero,mul_one]
    have b₀ : hopfCoord0 z.2 = (b:ℂ)*hopfCoord0 w.2 := by rw [← hb,hirzCoord_scale_0]
    have b₁ : hopfCoord1 z.2 = (b:ℂ)*hopfCoord1 w.2 := by rw [← hb,hirzCoord_scale_1]
    have h₀ : c * (hopfCoord1 w.1 * hopfCoord0 w.2) =
        hopfCoord1 z.1 * hopfCoord0 z.2 := congrFun hc (0 : Fin 3)
    have h₁ : c * (hopfCoord1 w.1 * hopfCoord1 w.2) =
        hopfCoord1 z.1 * hopfCoord1 z.2 := congrFun hc (1 : Fin 3)
    have h₂ : c * hopfCoord0 w.1 = hopfCoord0 z.1 := congrFun hc (2 : Fin 3)
    have h₃ : d * hopfCoord1 w.1 = hopfCoord1 z.1 := by
      have aux (u : ℂ) (hu : u ≠ 0)
          (he : c * (hopfCoord1 w.1 * u) = hopfCoord1 z.1 * ((b:ℂ)*u)) :
          d*hopfCoord1 w.1 = hopfCoord1 z.1 := by
        apply mul_right_cancel₀ (mul_ne_zero b.coe_ne_zero hu)
        calc
          d*hopfCoord1 w.1*((b:ℂ)*u) = (d*(b:ℂ))*(hopfCoord1 w.1*u) := by ring
          _ = _ := hd ▸ he
      rcases hirzOne_unit_coord_nonzero w.2 with h0 | h1
      · exact aux _ h0 (b₀ ▸ h₀)
      · exact aux _ h1 (b₁ ▸ h₁)
    have hn : Complex.normSq d = 1 := by
      have hnz := hopfUnitNormSq z.1
      have hnw := hopfUnitNormSq w.1
      change Complex.normSq (hopfCoord0 z.1) + Complex.normSq (hopfCoord1 z.1) = 1 at hnz
      change Complex.normSq (hopfCoord0 w.1) + Complex.normSq (hopfCoord1 w.1) = 1 at hnw
      have hcSq : Complex.normSq c = Complex.normSq d := by
        calc
          Complex.normSq c = Complex.normSq (d * (b:ℂ)) := congrArg Complex.normSq hd.symm
          _ = Complex.normSq d * Complex.normSq (b:ℂ) := Complex.normSq_mul _ _
          _ = _ := by rw [b.normSq_coe,mul_one]
      rw [← h₂,← h₃,Complex.normSq_mul c _,Complex.normSq_mul d _,hcSq,← mul_add,
        hnw,mul_one] at hnz
      exact hnz
    let a : Circle := ⟨d,by
      change d ∈ Metric.sphere (0:ℂ) 1
      apply mem_sphere_zero_iff_norm.mpr
      rw [Complex.normSq_eq_norm_sq] at hn
      nlinarith [norm_nonneg d]⟩
    refine ⟨(a,b),Prod.ext ?_ hb⟩
    change hirzDiagonalSphere (a*b^1) a w.1 = z.1
    apply hirzDiagonalSphere_eq_of_coords
    · rw [pow_one,hirzDiagonalSphere_0,Circle.coe_mul]
      change (d*(b:ℂ))*hopfCoord0 w.1 = _
      rw [hd]
      exact h₂
    · rw [hirzDiagonalSphere_1]
      exact h₃

private theorem hirzOneCoefficients (x : HopfCoords 2) (v : ReebUnitSphere 1)
    (h : x 0 * hopfCoord1 v = x 1 * hopfCoord0 v) :
    ∃ k : ℂ, x 0 = k * hopfCoord0 v ∧ x 1 = k * hopfCoord1 v := by
  rcases hirzOne_unit_coord_nonzero v with h0 | h1
  · refine ⟨x 0 / hopfCoord0 v, (div_mul_cancel₀ _ h0).symm, ?_⟩
    apply mul_right_cancel₀ h0
    rw [show x 0 / hopfCoord0 v * hopfCoord1 v * hopfCoord0 v =
      x 0 * hopfCoord1 v by rw [mul_right_comm,div_mul_cancel₀ _ h0]]
    exact h.symm
  · refine ⟨x 1 / hopfCoord1 v, ?_, (div_mul_cancel₀ _ h1).symm⟩
    apply mul_right_cancel₀ h1
    rw [show x 1 / hopfCoord1 v * hopfCoord0 v * hopfCoord1 v =
      x 1 * hopfCoord0 v by rw [mul_right_comm,div_mul_cancel₀ _ h1]]
    exact h

theorem hirzOneSphereToIncidence_surjective : Function.Surjective hirzOneSphereToIncidence := by
  intro p
  let x : HopfCoords 2 := p.val.1.rep
  have hx : x ≠ 0 := p.val.1.rep_nonzero
  obtain ⟨v,hv⟩ := (hopfProjection_isQuotientMap 1).surjective p.val.2
  have h : x 0 * hopfCoord1 v = x 1 * hopfCoord0 v := by
    have h' : hirzOneIncidence (Projectivization.mk ℂ x hx,πₕ v) := by
      rw [hv,Projectivization.mk_rep]
      exact p.property
    exact (hirzOneIncidence_mk_iff _ _ _ _).1 h'
  obtain ⟨k,h₀,h₁⟩ := hirzOneCoefficients x v h
  let y : HopfCoords 1 := ![x 2,k]
  have hy : y ≠ 0 := by
    intro he
    have h₂ : x 2 = 0 := congrFun he (0 : Fin 2)
    have hk : k = 0 := congrFun he (1 : Fin 2)
    rw [hk,zero_mul] at h₀ h₁
    exact hx (funext (fun i ↦ by fin_cases i <;> assumption))
  let u := normalizeHopfRaw 1 ⟨y,hy⟩
  let a : ℂ := (↑(‖realifyHopfCoords 1 y‖⁻¹) : ℂ)
  have hu := normalizeHopfRaw_complexCoords 1 ⟨y,hy⟩
  have hu₀ : hopfCoord0 u = a * x 2 := congrFun hu (0 : Fin 2)
  have hu₁ : hopfCoord1 u = a * k := congrFun hu (1 : Fin 2)
  have he : a • x = hirzOneTriple (u,v) := by
    funext i
    fin_cases i
    · change a*x 0 = hopfCoord1 u*hopfCoord0 v
      rw [h₀,hu₁,mul_assoc]
    · change a*x 1 = hopfCoord1 u*hopfCoord1 v
      rw [h₁,hu₁,mul_assoc]
    · exact hu₀.symm
  refine ⟨(u,v),Subtype.ext (Prod.ext ?_ hv)⟩
  change Projectivization.mk ℂ _ _ = p.val.1
  exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a,he⟩).trans p.val.1.mk_rep

end CannasHarness.Delzant.Ch29Hirzebruch
