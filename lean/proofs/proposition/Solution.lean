-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Geometry.RectangleRowmotionHomomesy

open D5.S3.Combinatorics.Geometry
open scoped symmDiff

theorem wishpool_solution : wishpool_target_prop := by
  intro m n N hm hn e he I hI
  have reverseExtension : RowmotionEndpointTransport.ReverseExtension e := by
    simpa only [ElderLafreniere49.ReverseExtension, RowmotionEndpointTransport.ReverseExtension]
      using he
  have toggle_eq (x : ElderLafreniere49.Point m n) (S : Set (ElderLafreniere49.Point m n)) :
      ElderLafreniere49.toggle x S = RowmotionEndpointTransport.toggle x S := by
    unfold ElderLafreniere49.toggle RowmotionEndpointTransport.toggle
    by_cases hS : (S ∆ {x}).OrdConnected <;>
      simp (disch := assumption) only [if_pos, if_neg]
  have trace_eq (S : Set (ElderLafreniere49.Point m n)) (k : ℕ) :
      ElderLafreniere49.trace e S k = RowmotionEndpointTransport.trace e S k := by
    induction k with
    | zero =>
        simp only [ElderLafreniere49.trace, RowmotionEndpointTransport.trace]
    | succ k ih =>
        by_cases hk : k < N
        · simpa only [ElderLafreniere49.trace, RowmotionEndpointTransport.trace, dif_pos hk, ih]
            using toggle_eq (e ⟨k, hk⟩) (RowmotionEndpointTransport.trace e S k)
        · simpa only [ElderLafreniere49.trace, RowmotionEndpointTransport.trace, dif_neg hk] using ih
  have step_eq :
      (fun S => ElderLafreniere49.trace e S N) = (fun S => RowmotionEndpointTransport.trace e S N) :=
    funext fun S => trace_eq S N
  have orbit_eq :
      ElderLafreniere49.literalOrbit e I = RectangleRowmotionHomomesy.literalOrbit e I := by
    apply Finset.ext
    intro S
    simp only [ElderLafreniere49.literalOrbit, RectangleRowmotionHomomesy.literalOrbit,
      Finset.mem_filter, Finset.mem_univ, true_and, step_eq]
  simpa only [orbit_eq, ElderLafreniere49.maxMinusMin, RectangleRowmotionHomomesy.maxMinusMin]
    using RectangleRowmotionHomomesy.result (m := m) (n := n) (N := N)
      hm hn e reverseExtension I hI
