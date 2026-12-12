import CannasHarness.Chapter05LiteralSlitPolar
import Mathlib.Topology.Homotopy.Path

/-! Two actual paths going from a common tip into the exterior of
a horizontal slit are homotopic in that exterior with the tip
adjoined if they have equal real angle variation at the midpoint.
An explicit radial envelope keeps the angular interpolation exterior;
compactness handles the common exterior endpoint. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeSlitPathHomotopy
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation Ch05NativePlaneDisplacementAngle
  Ch05OrderedChordAngle Ch05LiteralSlitPolar

def slitPath {a b : VectorPlane} (P : Path a b) (hb : b ∉ axisSlit)
    (hP : ∀ t, P t = a ∨ P t ∉ axisSlit) :
    Path (⟨a,Or.inl rfl⟩ : SlitWithTip a) ⟨b,Or.inr hb⟩ where
  toFun t := ⟨P t,hP t⟩
  continuous_toFun := P.continuous.subtype_mk hP
  source' := Subtype.ext P.source
  target' := Subtype.ext P.target

def slitHomotopyOfFamily {a b : VectorPlane} (P Q : Path a b) (hb : b ∉ axisSlit)
    (hP : ∀ t, P t = a ∨ P t ∉ axisSlit) (hQ : ∀ t, Q t = a ∨ Q t ∉ axisSlit)
    (F : C(I × I,VectorPlane))
    (hF : ∀ p, F p = a ∨ F p ∉ axisSlit)
    (h0 : ∀ t, F (0,t) = P t) (h1 : ∀ t, F (1,t) = Q t)
    (ha : ∀ t, F (t,0) = a) (he : ∀ t, F (t,1) = b) :
    Path.Homotopy (slitPath P hb hP) (slitPath Q hb hQ) where
  toFun p := ⟨F p,hF p⟩
  continuous_toFun := F.continuous.subtype_mk hF
  map_zero_left t := Subtype.ext (h0 t)
  map_one_left t := Subtype.ext (h1 t)
  prop' t t' ht' := by
    apply Subtype.ext
    rcases ht' with h | h
    · have hh : t' = 0 := h
      subst t'
      exact (ha t).trans P.source.symm
    · have hh : t' = 1 := h
      subst t'
      exact (he t).trans P.target.symm

private theorem tipOut_path_membership {a b : VectorPlane} {P : Path a b}
    (hP : ∀ t, t ≠ 0 → P t ∉ axisSlit) (t : I) : P t = a ∨ P t ∉ axisSlit := by
  by_cases ht : t = 0
  · exact Or.inl (ht ▸ P.source)
  · exact Or.inr (hP t ht)

private theorem tipOut_path_nonzero {a b : VectorPlane} {P : Path a b} (ha : slitRadius a = 1)
    (hP : ∀ t, t ≠ 0 → P t ∉ axisSlit) (t : I) : P t ≠ 0 := by
  intro h
  rcases tipOut_path_membership hP t with hh | hh
  · have hzero : a = 0 := hh.symm.trans h
    simp [hzero,slitRadius] at ha
  · exact hh (h ▸ zero_in_axisSlit)

def radialRoof (T : ℝ) (t : I) : ℝ :=
  (1+(t : ℝ))*min 1 ((1-(t : ℝ))/(1-T))

theorem continuous_radialRoof (T : ℝ) : Continuous (radialRoof T) :=
  (continuous_const.add continuous_subtype_val).mul
    (continuous_const.min ((continuous_const.sub continuous_subtype_val).div_const _))

theorem radialRoof_zero {T : ℝ} (h₀ : 0 ≤ T) (h₁ : T < 1) : radialRoof T 0 = 1 := by
  change (1+(0:ℝ))*min 1 ((1-0)/(1-T)) = 1
  rw [min_eq_left _]
  · ring
  · apply (le_div_iff₀ (sub_pos.mpr h₁)).2
    linarith

theorem radialRoof_one {T : ℝ} : radialRoof T 1 = 0 := by
  change (1+(1:ℝ))*min 1 ((1-1)/(1-T)) = 0
  simp

theorem one_lt_radialRoof {T : ℝ} (h₁ : T < 1) {t : I}
    (ht : t ≠ 0) (htT : (t : ℝ) ≤ T) : 1 < radialRoof T t := by
  have ht' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun e => ht (Subtype.ext e.symm))
  change 1 < (1+(t : ℝ))*min 1 ((1-(t : ℝ))/(1-T))
  rw [min_eq_left ((le_div_iff₀ (sub_pos.mpr h₁)).2 (by linarith)),mul_one]
  linarith

private theorem near_right_endpoint {F : C(I × I,VectorPlane)} {b : VectorPlane}
    (hb : b ∉ axisSlit) (hF : ∀ w,F (w,1) = b) :
    ∃ T : ℝ, 0 ≤ T ∧ T < 1 ∧ ∀ w t : I, T < (t : ℝ) → F (w,t) ∉ axisSlit := by
  let N : Set (I × I) := F ⁻¹' axisSlitᶜ
  have hN : IsOpen N := axisSlit_closed.isOpen_compl.preimage F.continuous
  have hn : (univ : Set I) ×ˢ ({1} : Set I) ⊆ N := by
    intro p hp
    change F p ∉ axisSlit
    have hh : p.2 = 1 := hp.2
    rcases p with ⟨w,t⟩
    change t = 1 at hh
    rw [hh,hF]
    exact hb
  obtain ⟨U,V,_,hV,hU,h1,huv⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set I)) isCompact_singleton hN hn
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hV 1 (h1 (mem_singleton 1))
  have hmin : 0 < min (e / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  let T := 1 - min (e / 2) (1 / 2)
  refine ⟨T,?_ ,?_ ,?_⟩
  · dsimp [T]; linarith [min_le_right (e/2) (1/2)]
  · dsimp [T]; linarith
  · intro w t ht
    apply huv
    refine ⟨hU (mem_univ _),hball ?_⟩
    rw [Metric.mem_ball]
    change |(t : ℝ)-1| < e
    rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)]
    dsimp [T] at ht
    linarith [min_le_left (e/2) (1/2)]

/-- The exact available slit comparison, with no point of the slit
other than the common start available during the whole homotopy. -/
theorem angular_variation_equal_gives_slit_relative_homotopy
    {a b : VectorPlane} (P Q : Path a b) (ha : slitRadius a = 1) (hb : b ∉ axisSlit)
    (hP : ∀ t, t ≠ 0 → P t ∉ axisSlit) (hQ : ∀ t, t ≠ 0 → Q t ∉ axisSlit)
    (hV : angularVariation (positionAngle P.toContinuousMap (tipOut_path_nonzero ha hP)) =
      angularVariation (positionAngle Q.toContinuousMap (tipOut_path_nonzero ha hQ))) :
    ∃ F : C(I × I,VectorPlane),
      (∀ w t : I, F (w,t) = a ∨ F (w,t) ∉ axisSlit) ∧
      (∀ t : I, F (0,t) = P t) ∧ (∀ t : I, F (1,t) = Q t) ∧
      (∀ w : I, F (w,0) = a) ∧ (∀ w : I, F (w,1) = b) := by
  let A := positionAngle P.toContinuousMap (tipOut_path_nonzero ha hP)
  let B := positionAngle Q.toContinuousMap (tipOut_path_nonzero ha hQ)
  have hAB : A 0 = B 0 := by
    apply congrArg planeAngle
    apply Subtype.ext
    exact P.source.trans Q.source.symm
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk_surjective (A 0)
  change (c : TurnCircle) = A 0 at hc
  let U := absoluteAngle A c
  let V := absoluteAngle B c
  have hc' : (c : TurnCircle) = B 0 := hc.trans hAB
  have hU0 : U 0 = c := absoluteAngle_zero _ _
  have hV0 : V 0 = c := absoluteAngle_zero _ _
  have hU1V1 : U 1 = V 1 := by
    change angularVariation A + c = angularVariation B + c
    rw [hV]
  let rP : C(I,ℝ) := ⟨fun t => slitRadius (P t),continuous_slitRadius.comp P.continuous⟩
  let rQ : C(I,ℝ) := ⟨fun t => slitRadius (Q t),continuous_slitRadius.comp Q.continuous⟩
  have hrP (t : I) : 0 < rP t := slitRadius_pos (tipOut_path_nonzero ha hP t)
  have hrQ (t : I) : 0 < rQ t := slitRadius_pos (tipOut_path_nonzero ha hQ t)
  have hrPa : rP 0 = 1 := by change slitRadius (P 0)=1;rw [P.source,ha]
  have hrQa : rQ 0 = 1 := by change slitRadius (Q 0)=1;rw [Q.source,ha]
  have hrPb : rP 1 = slitRadius b := congrArg slitRadius P.target
  have hrQb : rQ 1 = slitRadius b := congrArg slitRadius Q.target
  have hRecP (t : I) : polarRay (rP t) (U t : TurnCircle) = P t :=
    radius_and_absoluteAngle_recover P.toContinuousMap (tipOut_path_nonzero ha hP) hc t
  have hRecQ (t : I) : polarRay (rQ t) (V t : TurnCircle) = Q t :=
    radius_and_absoluteAngle_recover Q.toContinuousMap (tipOut_path_nonzero ha hQ) hc' t
  let R : C(I × I,ℝ) :=
    ⟨fun p => realInterpolate (rP p.2) (rQ p.2) p.1,
      continuous_realInterpolate continuous_fst (rP.continuous.comp continuous_snd)
        (rQ.continuous.comp continuous_snd)⟩
  let G : C(I × I,ℝ) :=
    ⟨fun p => realInterpolate (U p.2) (V p.2) p.1,
      continuous_realInterpolate continuous_fst (U.continuous.comp continuous_snd)
        (V.continuous.comp continuous_snd)⟩
  let W : C(I × I,VectorPlane) :=
    ⟨fun p => polarRay (R p) (G p : TurnCircle),continuous_polarRay R.continuous
      ((AddCircle.continuous_mk' (1 : ℝ)).comp G.continuous)⟩
  have hRpos (p : I × I) : 0 < R p := by
    have h := realInterpolate_lt (hrP p.2) (hrQ p.2) p.1
    rwa [realInterpolate_self] at h
  have hWa (w : I) : W (w,0) = a := by
    change polarRay (realInterpolate (rP 0) (rQ 0) w)
      (realInterpolate (U 0) (V 0) w : TurnCircle) = a
    rw [hrPa,hrQa,hU0,hV0,realInterpolate_self,realInterpolate_self,← hU0]
    exact (congrArg (fun rr => polarRay rr (U 0 : TurnCircle)) hrPa.symm).trans
      ((hRecP 0).trans P.source)
  have hWb (w : I) : W (w,1) = b := by
    change polarRay (realInterpolate (rP 1) (rQ 1) w)
      (realInterpolate (U 1) (V 1) w : TurnCircle) = b
    rw [hrPb,hrQb,← hU1V1,realInterpolate_self,realInterpolate_self,← hrPb,hRecP,P.target]
  obtain ⟨T,hT0,hT1,hT⟩ := near_right_endpoint hb hWb
  let K : C(I,ℝ) := ⟨radialRoof T,continuous_radialRoof T⟩
  have hK0 : K 0 = 1 := radialRoof_zero hT0 hT1
  have hK1 : K 1 = 0 := radialRoof_one
  let M : C(I × I,VectorPlane) :=
    ⟨fun p => polarRay (max (R p) (K p.2)) (G p : TurnCircle),
      continuous_polarRay (R.continuous.max (K.continuous.comp continuous_snd))
        ((AddCircle.continuous_mk' (1 : ℝ)).comp G.continuous)⟩
  have hMa (w : I) : M (w,0) = a := by
    change polarRay (max (realInterpolate (rP 0) (rQ 0) w) (K 0))
      (realInterpolate (U 0) (V 0) w : TurnCircle) = a
    rw [hrPa,hrQa,hK0,realInterpolate_self,max_self]
    have he := hWa w
    change polarRay (realInterpolate (rP 0) (rQ 0) w)
      (realInterpolate (U 0) (V 0) w : TurnCircle) = a at he
    rwa [hrPa,hrQa,realInterpolate_self] at he
  have hMb (w : I) : M (w,1) = b := by
    change polarRay (max (R (w,1)) (K 1)) (G (w,1) : TurnCircle) = b
    rw [hK1,max_eq_left (hRpos (w,1)).le]
    exact hWb w
  have hM (w t : I) : M (w,t) = a ∨ M (w,t) ∉ axisSlit := by
    by_cases hs : t = 0
    · exact Or.inl (hs ▸ hMa w)
    right
    change polarRay (max (R (w,t)) (K t)) (G (w,t) : TurnCircle) ∉ axisSlit
    by_cases ht : (t : ℝ) ≤ T
    · exact polarRay_outside_of_one_lt ((one_lt_radialRoof hT1 hs ht).trans_le (le_max_right _ _)) _
    · exact polarRay_outward_preserves_exterior (hRpos (w,t)) (le_max_left _ _) _ (hT w t (lt_of_not_ge ht))
  have raised {J : Path a b} (rho : C(I,ℝ)) (lam : C(I,ℝ))
      (hrho : ∀ t, 0 < rho t) (h0rho : rho 0 = 1)
      (hrec : ∀ t, polarRay (rho t) (lam t : TurnCircle) = J t)
      (hJ : ∀ t,t ≠ 0 → J t ∉ axisSlit) :
      ∃ D : Path a b, ∃ hD : ∀ t, D t = a ∨ D t ∉ axisSlit,
        (∀ t,D t = polarRay (max (rho t) (K t)) (lam t : TurnCircle)) ∧
        Nonempty (Path.Homotopy (slitPath J hb (tipOut_path_membership hJ)) (slitPath D hb hD)) := by
    let F : C(I × I,VectorPlane) :=
      ⟨fun p => polarRay (realInterpolate (rho p.2) (max (rho p.2) (K p.2)) p.1)
        (lam p.2 : TurnCircle),
        continuous_polarRay
          (continuous_realInterpolate continuous_fst (rho.continuous.comp continuous_snd)
            ((rho.continuous.max K.continuous).comp continuous_snd))
          ((AddCircle.continuous_mk' (1 : ℝ)).comp (lam.continuous.comp continuous_snd))⟩
    have hFa (w : I) : F (w,0) = a := by
      change polarRay (realInterpolate (rho 0) (max (rho 0) (K 0)) w) (lam 0 : TurnCircle) = a
      rw [h0rho,hK0,max_self,realInterpolate_self]
      exact (congrArg (fun rr => polarRay rr (lam 0 : TurnCircle)) h0rho.symm).trans
        ((hrec 0).trans J.source)
    have hFb (w : I) : F (w,1) = b := by
      change polarRay (realInterpolate (rho 1) (max (rho 1) (K 1)) w) (lam 1 : TurnCircle) = b
      rw [hK1,max_eq_left (hrho 1).le,realInterpolate_self,hrec,J.target]
    have hF (p : I × I) : F p = a ∨ F p ∉ axisSlit := by
      by_cases ht : p.2 = 0
      · exact Or.inl (by rcases p with ⟨w,t⟩; change t = 0 at ht; subst t; exact hFa w)
      right
      apply polarRay_outward_preserves_exterior (hrho p.2) _ (lam p.2 : TurnCircle)
        (fun he => hJ p.2 ht ((hrec p.2) ▸ he))
      unfold realInterpolate
      have hh := mul_le_mul_of_nonneg_left (le_max_left (rho p.2) (K p.2)) p.1.2.1
      linarith
    let D : Path a b :=
      { toFun := fun t => F (1,t)
        continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
        source' := hFa 1, target' := hFb 1 }
    have hD (t : I) : D t = a ∨ D t ∉ axisSlit := hF (1,t)
    refine ⟨D,hD,?_,⟨slitHomotopyOfFamily J D hb (tipOut_path_membership hJ) hD
      F hF ?_ (fun _ => rfl) hFa hFb⟩⟩
    · intro t
      change polarRay (realInterpolate (rho t) (max (rho t) (K t)) 1) (lam t : TurnCircle) = _
      rw [realInterpolate_one]
    · intro t
      change polarRay (realInterpolate (rho t) (max (rho t) (K t)) 0) (lam t : TurnCircle) = _
      rw [realInterpolate_zero,hrec]
  obtain ⟨P',hP',eP',⟨H₀⟩⟩ := raised rP U hrP hrPa hRecP hP
  obtain ⟨Q',hQ',eQ',⟨H₁⟩⟩ := raised rQ V hrQ hrQa hRecQ hQ
  let H : Path.Homotopy (slitPath P' hb hP') (slitPath Q' hb hQ') :=
    slitHomotopyOfFamily P' Q' hb hP' hQ' M (fun p => hM p.1 p.2)
      (by intro t
          change polarRay (max (realInterpolate (rP t) (rQ t) 0) (K t))
            (realInterpolate (U t) (V t) 0 : TurnCircle) = _
          rw [realInterpolate_zero,realInterpolate_zero,eP'])
      (by intro t
          change polarRay (max (realInterpolate (rP t) (rQ t) 1) (K t))
            (realInterpolate (U t) (V t) 1 : TurnCircle) = _
          rw [realInterpolate_one,realInterpolate_one,eQ'])
      hMa hMb
  let C := H₀.trans (H.trans H₁.symm)
  refine ⟨⟨fun p => (C p).val,continuous_subtype_val.comp C.continuous⟩,
    fun w t => (C (w,t)).property,?_ ,?_ ,?_ ,?_⟩
  · intro t; exact congrArg Subtype.val (C.map_zero_left t)
  · intro t; exact congrArg Subtype.val (C.map_one_left t)
  · intro w; exact congrArg Subtype.val (C.source w)
  · intro w; exact congrArg Subtype.val (C.target w)

#print axioms slitHomotopyOfFamily
#print axioms angular_variation_equal_gives_slit_relative_homotopy
end CannasHarness.Ch05NativeSlitPathHomotopy
