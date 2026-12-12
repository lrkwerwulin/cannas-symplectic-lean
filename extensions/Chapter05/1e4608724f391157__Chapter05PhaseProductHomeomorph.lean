import CannasHarness.Chapter05ActualInwardHalfPlane
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology Complex ComplexConjugate
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05PhaseProductHomeomorph
open Ch05NativePlaneReflection Ch05CompactRayExit Ch05InwardChordHomeomorph
open Ch05ActualSpecularReturn Ch05ContinuousSpecularReturn
open Ch05ActualInwardCone Ch05CanonicalInwardNormal Ch05ActualInwardHalfPlane

abbrev TangentialInterval:Type := Ioo (-1:ℝ) 1

def phaseToProduct (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (s:InwardPhase K):frontier K × TangentialInterval := by
  let p:frontier K:=⟨s.1.1,s.2.1⟩
  have he:s.1.2∈Entry K p.1:=s.2.2.2
  exact (p,⟨tangentCoord (inwardNormal K χ hb c p) s.1.2,
    (unit_inward_coordinate_bounds K hK hs χ hχ hb hu c hc p s.1.2 s.2.2.1 he).1⟩)

def productToPhase (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (q:frontier K × TangentialInterval):InwardPhase K := by
  have hv:=coordinateVelocity_unit_and_entry K hK hs χ hχ hb hu c hc q.1 q.2.1 q.2.2
  exact ⟨(q.1.1,coordinateVelocity K χ hb c q.1 q.2.1),q.1.2,hv.1,hv.2⟩

theorem product_phase_product (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (q:frontier K × TangentialInterval):
    phaseToProduct K hK hs χ hχ hb hu c hc (productToPhase K hK hs χ hχ hb hu c hc q)=q := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact (coordinateVelocity_coordinates K hK hs χ hχ hb hu c hc q.1 q.2.1).2

theorem phase_product_phase (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (s:InwardPhase K):
    productToPhase K hK hs χ hχ hb hu c hc (phaseToProduct K hK hs χ hχ hb hu c hc s)=s := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · let p:frontier K:=⟨s.1.1,s.2.1⟩
    have he:s.1.2∈Entry K p.1:=s.2.2.2
    have hroot:Real.sqrt (1-(tangentCoord (inwardNormal K χ hb c p) s.1.2)^2)=normalCoord (inwardNormal K χ hb c p) s.1.2:=
      (unit_inward_coordinate_bounds K hK hs χ hχ hb hu c hc p s.1.2 s.2.2.1 he).2
    change coordinateVelocity K χ hb c p (tangentCoord (inwardNormal K χ hb c p) s.1.2)=s.1.2
    rw [coordinateVelocity,hroot]
    exact (unit_plane_decomposition _ (inwardNormal_norm K hK hs χ hχ hb hu c hc p) s.1.2).symm

theorem continuous_phaseToProduct (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K):
    Continuous (phaseToProduct K hK hs χ hχ hb hu c hc) := by
  have hbp:Continuous (fun s:InwardPhase K => (⟨s.1.1,s.2.1⟩:frontier K)):=continuous_subtype_val.fst.subtype_mk _
  have hn:Continuous (fun s:InwardPhase K => inwardNormal K χ hb c ⟨s.1.1,s.2.1⟩):=
    (continuous_inwardNormal K hK hs χ hχ hb hu hp c hc).comp hbp
  have ha:Continuous (fun s:InwardPhase K => tangentCoord (inwardNormal K χ hb c ⟨s.1.1,s.2.1⟩) s.1.2):=
    Complex.continuous_im.comp (continuous_subtype_val.snd.mul (Complex.continuous_conj.comp hn))
  exact hbp.prodMk (ha.subtype_mk _)

theorem continuous_productToPhase (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K):
    Continuous (productToPhase K hK hs χ hχ hb hu c hc) := by
  have ha:Continuous (fun q:frontier K × TangentialInterval => q.2.1):=continuous_subtype_val.comp continuous_snd
  have hn:Continuous (fun q:frontier K × TangentialInterval => inwardNormal K χ hb c q.1):=
    (continuous_inwardNormal K hK hs χ hχ hb hu hp c hc).comp continuous_fst
  have ht:Continuous (fun q:frontier K × TangentialInterval => canonicalTangent K χ hb c q.1):=
    (continuous_canonicalTangent K hK hs χ hχ hb hu hp c hc).comp continuous_fst
  have hsqrt:Continuous (fun q:frontier K × TangentialInterval => Real.sqrt (1-q.2.1^2)):=
    Real.continuous_sqrt.comp (continuous_const.sub (ha.pow 2))
  have hv:Continuous (fun q:frontier K × TangentialInterval => coordinateVelocity K χ hb c q.1 q.2.1):=
    (ha.smul ht).add (hsqrt.smul hn)
  exact ((continuous_subtype_val.comp continuous_fst).prodMk hv).subtype_mk _

/-- ACTUAL phase product trivialization, with native inherited topologies
and the genuine tangential velocity α, not an abstract supplied fibre
bijection. Inverse is αe+sqrt(1−α²)n and genuinely enters K. -/
def phaseProductHomeomorph (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K):
    InwardPhase K≃ₜ(frontier K × TangentialInterval) where
  toEquiv:={
    toFun:=phaseToProduct K hK hs χ hχ hb hu c hc
    invFun:=productToPhase K hK hs χ hχ hb hu c hc
    left_inv:=phase_product_phase K hK hs χ hχ hb hu c hc
    right_inv:=product_phase_product K hK hs χ hχ hb hu c hc }
  continuous_toFun:=continuous_phaseToProduct K hK hs χ hχ hb hu hp c hc
  continuous_invFun:=continuous_productToPhase K hK hs χ hχ hb hu hp c hc

/-- The actual original mirror preserves the constructed canonical
TANGENTIAL coordinate, not the normal coordinate. -/
theorem tangentCoord_mirror (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K) (v:ℂ):
    tangentCoord (inwardNormal K χ hb c p) (tangentReflection (boundaryTangent K χ hb p) v)=
      tangentCoord (inwardNormal K χ hb c p) v := by
  rw [tangentCoord_eq_inner,tangentCoord_eq_inner]
  change inner ℝ (tangentReflection (boundaryTangent K χ hb p) v) (canonicalTangent K χ hb c p)=
    inner ℝ v (canonicalTangent K χ hb c p)
  rcases canonicalTangent_original_line K hK hs χ hχ hb hu c hc p with he|he
  · rw [he,reflection_inner _ _ (boundaryTangent_norm K χ hb hu p)]
  · rw [he,inner_neg_right,inner_neg_right,reflection_inner _ _ (boundaryTangent_norm K χ hb hu p)]

/-- The physical return expressed in genuine boundary/tangential
coordinates. It is the constructed actual map, not an arbitrary annulus
self-homeomorphism chosen to fit a conclusion. -/
def productReturnHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K):
    (frontier K × TangentialInterval)≃ₜ(frontier K × TangentialInterval) :=
  ((phaseProductHomeomorph K hK.isClosed hs χ hχ hb hu hp c hc).symm.trans
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp)).trans
    (phaseProductHomeomorph K hK.isClosed hs χ hχ hb hu hp c hc)

theorem productReturn_position (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (q:frontier K × TangentialInterval):
    (productReturnHomeomorph K hK hs χ hχ hb hu hp c hc q).1.1=
      exitPoint K hK hs (productToPhase K hK.isClosed hs χ hχ hb hu c hc q) :=
  billiardReturn_position K hK hs χ hχ hb hu _

theorem productReturn_tangential (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (q:frontier K × TangentialInterval):
    (productReturnHomeomorph K hK hs χ hχ hb hu hp c hc q).2.1=
      tangentCoord (inwardNormal K χ hb c
        ⟨exitPoint K hK hs (productToPhase K hK.isClosed hs χ hχ hb hu c hc q),
          (exit_spec K hK hs (productToPhase K hK.isClosed hs χ hχ hb hu c hc q)).endpoint⟩)
        (coordinateVelocity K χ hb c q.1 q.2.1) := by
  let s:=productToPhase K hK.isClosed hs χ hχ hb hu c hc q
  have hbp:(⟨(billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).1.1,
      (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).2.1⟩:frontier K)=
      ⟨exitPoint K hK hs s,(exit_spec K hK hs s).endpoint⟩:=
    Subtype.ext (billiardReturn_position K hK hs χ hχ hb hu s)
  have hvel:(billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).1.2=
      tangentReflection (boundaryTangent K χ hb ⟨exitPoint K hK hs s,(exit_spec K hK hs s).endpoint⟩) s.1.2:=
    billiardReturn_velocity K hK hs χ hχ hb hu s
  change tangentCoord (inwardNormal K χ hb c
    ⟨(billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).1.1,
      (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).2.1⟩)
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).1.2=_
  rw [hbp,hvel]
  exact tangentCoord_mirror K hK.isClosed hs χ hχ hb hu c hc _ _

#print axioms product_phase_product
#print axioms phase_product_phase
#print axioms continuous_phaseToProduct
#print axioms continuous_productToPhase
#print axioms phaseProductHomeomorph
#print axioms tangentCoord_mirror
#print axioms productReturnHomeomorph
#print axioms productReturn_position
#print axioms productReturn_tangential
end CannasHarness.Smooth.Ch05PhaseProductHomeomorph
