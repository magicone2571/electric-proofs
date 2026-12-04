import Ext.BSCollinsFL17

/-!
# `Ext.FL17All644` — All `644 / 644` `FL-17` MS-Cousin Presentations Certified in Lean

Each of the `644` board start presentations in `all644_obstruction_manifest.json` is verified
by kernel reduction (`by decide` on `checkFL17Batch`) and lifted via `FL17_batch_obstructed`.
-/

namespace Ext.FL17All644

open Ext.BSCollinsFL17

def fl17Chunk0 : List FL17Item := [
  -- ac-00675
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-02415
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-02571
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-03320
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-06469
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-06615
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-07430
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-08606
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-09310
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09811
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01358
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-02377
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02399
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02985
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-03417
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-03523
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-04931
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-05335
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-06770
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-09804
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-00085
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01207
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-01414
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-01776
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-01972
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-03344
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-03531
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03800
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-05107
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-09136
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-02119
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-04071
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-04078
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-05734
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-05993
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06954
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-06996
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-07178
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08927
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-09766
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-02163
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-03214
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03863
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06487
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-07344
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-09415
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-00772
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01269
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-03091
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-04063
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-06295
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-07034
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03692
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-04032
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05495
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05502
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-07210
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-10044
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-01519
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-04300
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05938
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-05983
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-07270
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-07311
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-07807
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-07881
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-08344
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-09350
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00266
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-03390
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03670
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-04736
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-04973
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-05455
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-07438
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08991
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-09270
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-10076
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-02093
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-02678
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-02774
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] }
]

theorem fl17Chunk0_ok : checkFL17Batch fl17Chunk0 = true := by decide

theorem fl17Chunk0_obstructed : ∀ it ∈ fl17Chunk0, FL17Obstructed it :=
  FL17_batch_obstructed fl17Chunk0_ok

theorem fl17Chunk0_len : fl17Chunk0.length = 81 := rfl

def fl17Chunk1 : List FL17Item := [
  -- ac-04233
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-04550
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-05308
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-06164
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06637
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-07634
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-09001
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02244
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-03274
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-04743
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-05276
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-06179
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-07394
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-08481
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-09677
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09952
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-10001
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-03194
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06006
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-06092
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-08102
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-08695
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-10061
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-01369
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03571
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-06559
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07191
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-08891
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-09408
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-02549
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-04812
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07907
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-08157
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09095
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-09605
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-00474
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-01152
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-02055
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-02190
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02234
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02912
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-07080
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-07206
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-08159
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-09010
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-00354
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-02223
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-02318
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-03289
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-04189
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-04900
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-08046
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08293
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09072
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-09237
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-00114
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .x, .y, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-03962
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04484
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-04744
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-04777
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-05339
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-07497
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07769
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-07937
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-09713
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-00727
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-05082
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06450
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06953
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-06998
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-09153
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-01422
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01748
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-02367
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02832
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-05363
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-06484
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-00019
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-00347
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-01775
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04783
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] }
]

theorem fl17Chunk1_ok : checkFL17Batch fl17Chunk1 = true := by decide

theorem fl17Chunk1_obstructed : ∀ it ∈ fl17Chunk1, FL17Obstructed it :=
  FL17_batch_obstructed fl17Chunk1_ok

theorem fl17Chunk1_len : fl17Chunk1.length = 81 := rfl

def fl17Chunk2 : List FL17Item := [
  -- ac-08125
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09660
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-00874
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-01038
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-01446
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01858
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-02349
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-04521
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-04540
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-06436
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06805
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-08257
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-00955
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01490
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04339
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-04693
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-06114
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-06301
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-08105
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-08665
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-09714
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-09748
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-00292
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-01244
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-02144
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-04025
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .x], ty := [.Y] },
  -- ac-05238
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06404
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07796
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-08177
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-09291
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-09486
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-00324
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02321
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-07519
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08060
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-09199
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-09308
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-02085
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03218
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03766
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-05619
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-06294
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-08472
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-04056
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-04874
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-05265
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-06420
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-07297
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07845
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02910
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-03824
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05319
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-06663
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-08038
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09906
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-00132
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-02196
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-03121
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-04045
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-09194
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-10105
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04413
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05914
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-06346
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-07176
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-07643
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09690
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-00434
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-04092
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-06709
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07858
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07928
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-08694
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-01578
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03316
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01524
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08837
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00665
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07927
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02216
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .Y, .x, .x, .y, .X], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] }
]

theorem fl17Chunk2_ok : checkFL17Batch fl17Chunk2 = true := by decide

theorem fl17Chunk2_obstructed : ∀ it ∈ fl17Chunk2, FL17Obstructed it :=
  FL17_batch_obstructed fl17Chunk2_ok

theorem fl17Chunk2_len : fl17Chunk2.length = 81 := rfl

def fl17Chunk3 : List FL17Item := [
  -- ac-04720
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .Y, .x, .y, .x, .x, .y, .X], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-09827
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .y, .X, .X, .y, .x, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07958
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08820
  { n := 3, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00859
  { n := 4, bsSlot := true, r0 := [.Y, .X, .Y, .x, .y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-02982
  { n := 4, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09480
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02183
  { n := 5, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04064
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05271
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .x, .y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-02271
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05224
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .x, .y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-05250
  { n := 6, bsSlot := true, r0 := [.Y, .X, .y, .X, .y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-06739
  { n := 6, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02529
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .Y, .x, .Y, .X, .y, .y, .y, .X, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .Y, .x], ty := [.Y] },
  -- ac-03510
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06492
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .x, .y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-09410
  { n := 7, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03382
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09856
  { n := 8, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03507
  { n := 9, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07243
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04363
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05413
  { n := 10, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02600
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .Y, .x, .x, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06734
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .Y, .x, .y, .x, .Y, .X, .X], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-08984
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .y, .X, .X, .Y, .x, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00045
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03393
  { n := 3, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06495
  { n := 3, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], r1 := [.Y, .X, .Y, .x, .y, .x, .Y, .X, .X], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-01500
  { n := 4, bsSlot := true, r0 := [.Y, .X, .Y, .x, .y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-04312
  { n := 4, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09925
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00301
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02106
  { n := 5, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07814
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .x, .y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-00578
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02382
  { n := 6, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03877
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .x, .y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-03013
  { n := 7, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05059
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .x, .y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-08721
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05384
  { n := 8, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07124
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05925
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06160
  { n := 9, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03549
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-10005
  { n := 10, bsSlot := true, r0 := [.Y, .X, .y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02779
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06414
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-06529
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-08538
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08585
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-09261
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-00993
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-01895
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-03314
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06335
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-07217
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08118
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-00258
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-01983
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-02094
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04098
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-06703
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-08225
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08303
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09689
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06198
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06858
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00014
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07472
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .X, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00936
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01616
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-04857
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05076
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-08571
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-09002
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-00456
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-01170
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-02330
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] }
]

theorem fl17Chunk3_ok : checkFL17Batch fl17Chunk3 = true := by decide

theorem fl17Chunk3_obstructed : ∀ it ∈ fl17Chunk3, FL17Obstructed it :=
  FL17_batch_obstructed fl17Chunk3_ok

theorem fl17Chunk3_len : fl17Chunk3.length = 81 := rfl

def fl17Chunk4 : List FL17Item := [
  -- ac-07452
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07780
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08036
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-00475
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-01053
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01862
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-02056
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-08555
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-08894
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05092
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05652
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00616
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01178
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07242
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07744
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01644
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-04145
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06283
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-07171
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-08113
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-09440
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00480
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-01316
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01600
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-02032
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05081
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-05741
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-02354
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-02734
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-04514
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05839
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-08650
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-09099
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02844
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03306
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06368
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09673
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02323
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03732
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00413
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .X, .y, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02089
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .y, .x, .x, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05468
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08284
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02412
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02917
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01155
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-03116
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07861
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00635
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-03424
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05349
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-07750
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00054
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01866
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-02783
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .X, .Y, .Y, .Y, .X, .Y, .x, .y, .y, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .y, .x], gy := [.y], tx := [.Y, .Y, .Y, .x], ty := [.y] },
  -- ac-06378
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .X, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-08662
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02848
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08628
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05645
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06506
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00285
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08188
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03467
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .Y, .x, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08126
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .X, .Y, .x, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00056
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02803
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01336
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07925
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08289
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08689
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-09797
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01560
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-05253
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-05853
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07446
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03139
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .Y, .X, .y, .x, .y, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .y, .x], gy := [.Y], tx := [.y, .y, .x], ty := [.Y] },
  -- ac-04200
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08198
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-08390
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-10086
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] }
]

theorem fl17Chunk4_ok : checkFL17Batch fl17Chunk4 = true := by decide

theorem fl17Chunk4_obstructed : ∀ it ∈ fl17Chunk4, FL17Obstructed it :=
  FL17_batch_obstructed fl17Chunk4_ok

theorem fl17Chunk4_len : fl17Chunk4.length = 81 := rfl

def fl17Chunk5 : List FL17Item := [
  -- ac-00979
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04020
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03232
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06602
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00585
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08395
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02698
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .Y, .X, .Y, .x, .y, .x, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-02883
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .Y, .x, .x, .Y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09138
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .y, .X, .Y, .x, .Y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-10066
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .Y, .X, .X, .Y, .x, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05616
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05894
  { n := 3, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05480
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06466
  { n := 4, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], r1 := [.Y, .Y, .Y, .X, .Y, .Y, .X, .Y, .x, .y, .y, .x, .Y, .X], gx := [.y, .y, .x], gy := [.y], tx := [.Y, .Y, .x], ty := [.y] },
  -- ac-09567
  { n := 4, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03165
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09417
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02348
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04372
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00040
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09708
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01409
  { n := 8, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05357
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00588
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02984
  { n := 9, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00469
  { n := 10, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05797
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04619
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .y, .x, .x, .x, .y, .X], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05762
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .y, .X, .Y, .x, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00912
  { n := 3, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01761
  { n := 3, bsSlot := true, r0 := [.Y, .X, .y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08952
  { n := 3, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], r1 := [.Y, .Y, .x, .Y, .Y, .x, .y, .X, .y, .X, .y, .x], gx := [.Y, .Y, .x], gy := [.y], tx := [.y, .y, .x], ty := [.y] },
  -- ac-00701
  { n := 4, bsSlot := true, r0 := [.Y, .X, .y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02997
  { n := 4, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00271
  { n := 5, bsSlot := true, r0 := [.Y, .X, .y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04153
  { n := 5, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02897
  { n := 6, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .x, .y, .y, .y, .y, .y, .x, .y, .y, .y, .y, .y, .x, .y, .X], gx := [.y, .y, .y, .y, .y, .x], gy := [.y], tx := [.Y, .Y, .Y, .Y, .Y, .x], ty := [.y] },
  -- ac-03621
  { n := 6, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08239
  { n := 6, bsSlot := true, r0 := [.Y, .X, .y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02880
  { n := 7, bsSlot := true, r0 := [.Y, .X, .y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03312
  { n := 7, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07988
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .y, .x, .y, .x, .y, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-00524
  { n := 8, bsSlot := true, r0 := [.Y, .X, .y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01046
  { n := 8, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04244
  { n := 9, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09296
  { n := 9, bsSlot := true, r0 := [.Y, .X, .y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02887
  { n := 10, bsSlot := true, r0 := [.Y, .X, .y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08830
  { n := 10, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .x, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05117
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .Y, .X, .X, .y, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06785
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .y, .x, .x, .Y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06986
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .Y, .X, .y, .x, .y, .x, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-01310
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09020
  { n := 3, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07047
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08484
  { n := 4, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04024
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04845
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01525
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04737
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01607
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06001
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .X, .y, .x, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-07655
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04835
  { n := 8, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05404
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04280
  { n := 9, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06382
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07818
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09213
  { n := 10, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02422
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .y, .x, .x, .y, .X, .X], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03471
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .y, .X, .Y, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02319
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08064
  { n := 3, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07146
  { n := 4, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .x, .Y, .Y, .Y, .x, .y, .X, .y, .y, .y, .X, .y, .x], gx := [.Y, .Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .Y, .x], ty := [.Y] },
  -- ac-08761
  { n := 4, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09917
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04165
  { n := 5, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05431
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .X, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-07196
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01228
  { n := 6, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03818
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02291
  { n := 7, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] }
]

theorem fl17Chunk5_ok : checkFL17Batch fl17Chunk5 = true := by decide

theorem fl17Chunk5_obstructed : ∀ it ∈ fl17Chunk5, FL17Obstructed it :=
  FL17_batch_obstructed fl17Chunk5_ok

theorem fl17Chunk5_len : fl17Chunk5.length = 81 := rfl

def fl17Chunk6 : List FL17Item := [
  -- ac-07954
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00263
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06964
  { n := 8, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04573
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08670
  { n := 9, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02043
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05596
  { n := 10, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06801
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .Y, .X, .X, .X, .y, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07653
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .Y, .X, .X, .y, .x, .x, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06835
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07247
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05780
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06713
  { n := 4, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], r1 := [.Y, .Y, .Y, .X, .Y, .Y, .Y, .X, .Y, .x, .y, .y, .y, .x, .y, .y, .X], gx := [.y, .y, .y, .x], gy := [.y], tx := [.Y, .Y, .Y, .x], ty := [.y] },
  -- ac-08648
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07822
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08794
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03155
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06629
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .y, .x, .y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-08163
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06541
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07959
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05437
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-10064
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05045
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09534
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06271
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .X, .y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07413
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04967
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .Y, .X, .X, .Y, .x, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09294
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .Y, .X, .X, .X, .Y, .x, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02146
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06505
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04923
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06673
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02838
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07813
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00999
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .Y, .X, .Y, .X, .Y, .x, .y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-07520
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09196
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01116
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01991
  { n := 7, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], r1 := [.Y, .Y, .Y, .X, .Y, .Y, .Y, .X, .Y, .x, .y, .y, .y, .x, .Y, .Y, .X], gx := [.y, .y, .y, .x], gy := [.y], tx := [.Y, .Y, .Y, .x], ty := [.y] },
  -- ac-06669
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02706
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04216
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05394
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07771
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02865
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .X, .X, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04894
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .X, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02828
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .y, .X, .y, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09961
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .Y, .x, .x, .y, .X, .X], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-06185
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07338
  { n := 3, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03639
  { n := 4, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07627
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07733
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08928
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05355
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07586
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01017
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09075
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09386
  { n := 7, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .x, .Y, .Y, .Y, .x, .y, .X, .y, .y, .y, .X, .Y, .x], gx := [.Y, .Y, .Y, .x], gy := [.Y], tx := [.Y, .Y, .Y, .x], ty := [.Y] },
  -- ac-00909
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02568
  { n := 8, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01220
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04571
  { n := 9, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00446
  { n := 10, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02268
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .y, .X, .y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06576
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .Y, .X, .Y, .x, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07698
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .X, .Y, .x, .Y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03495
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07971
  { n := 3, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03825
  { n := 4, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09198
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01450
  { n := 5, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], r1 := [.Y, .Y, .Y, .Y, .X, .Y, .x, .y, .y, .y, .x, .y, .y, .y, .x, .Y, .X], gx := [.y, .y, .y, .x], gy := [.Y], tx := [.y, .y, .y, .x], ty := [.Y] },
  -- ac-01881
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03988
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01063
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07181
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02266
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-03222
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03666
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08618
  { n := 8, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] }
]

theorem fl17Chunk6_ok : checkFL17Batch fl17Chunk6 = true := by decide

theorem fl17Chunk6_obstructed : ∀ it ∈ fl17Chunk6, FL17Obstructed it :=
  FL17_batch_obstructed fl17Chunk6_ok

theorem fl17Chunk6_len : fl17Chunk6.length = 81 := rfl

def fl17Chunk7 : List FL17Item := [
  -- ac-01642
  { n := 9, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08801
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01902
  { n := 10, bsSlot := true, r0 := [.Y, .X, .Y, .X, .Y, .x, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04409
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .X, .Y, .x, .Y, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00764
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06570
  { n := 3, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X, .X, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02598
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .x, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04515
  { n := 4, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-02108
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-02407
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07407
  { n := 5, bsSlot := false, r0 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], r1 := [.Y, .Y, .Y, .X, .Y, .Y, .Y, .X, .Y, .Y, .x, .y, .y, .y, .x, .Y, .X], gx := [.y, .y, .y, .x], gy := [.y], tx := [.Y, .Y, .Y, .x], ty := [.y] },
  -- ac-09338
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .Y, .X, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-04343
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09687
  { n := 6, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00896
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01687
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09615
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .x, .y, .x, .Y, .X, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-06561
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09639
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .x, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04264
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08610
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .x, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05492
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07140
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .x, .x, .Y, .X, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00775
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-02958
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-04707
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-08676
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08922
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09227
  { n := 5, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-03171
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.Y], tx := [.y, .x], ty := [.Y] },
  -- ac-04320
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04682
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.Y], tx := [.Y, .x], ty := [.Y] },
  -- ac-05880
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .X, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.y, .x], gy := [.y], tx := [.Y, .x], ty := [.y] },
  -- ac-06357
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09008
  { n := 7, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .X, .y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.Y, .x], gy := [.y], tx := [.y, .x], ty := [.y] },
  -- ac-05218
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-07688
  { n := 8, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00323
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01969
  { n := 9, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04304
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08399
  { n := 10, bsSlot := true, r0 := [.Y, .Y, .Y, .x, .x, .Y, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01956
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .y, .x, .Y, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05811
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .y, .x, .x, .Y, .X, .X], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-01253
  { n := 3, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07231
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05131
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-05913
  { n := 4, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07514
  { n := 5, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09140
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01026
  { n := 6, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05242
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04636
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06520
  { n := 7, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04324
  { n := 8, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-08713
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00571
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06115
  { n := 9, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-07834
  { n := 10, bsSlot := true, r0 := [.Y, .X, .y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09274
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08168
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .X, .Y, .x, .Y, .x, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-08892
  { n := 2, bsSlot := false, r0 := [.Y, .Y, .Y, .X, .y, .y, .x], r1 := [.Y, .X, .Y, .x, .x, .Y, .X, .X], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-00164
  { n := 3, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01502
  { n := 3, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .X, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03374
  { n := 4, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09602
  { n := 4, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04170
  { n := 5, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-04649
  { n := 5, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-05217
  { n := 6, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-09601
  { n := 6, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01765
  { n := 7, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-09553
  { n := 7, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-03355
  { n := 8, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04605
  { n := 8, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-01307
  { n := 9, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] },
  -- ac-04569
  { n := 9, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-00406
  { n := 10, bsSlot := true, r0 := [.Y, .X, .X, .Y, .x, .Y, .x, .x], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.Y], tx := [.x], ty := [.Y] },
  -- ac-06273
  { n := 10, bsSlot := true, r0 := [.Y, .X, .Y, .x, .x, .Y, .X, .X], r1 := [.Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .X, .y, .y, .y, .y, .y, .y, .y, .y, .y, .y, .x], gx := [.x], gy := [.y], tx := [.x], ty := [.y] }
]

theorem fl17Chunk7_ok : checkFL17Batch fl17Chunk7 = true := by decide

theorem fl17Chunk7_obstructed : ∀ it ∈ fl17Chunk7, FL17Obstructed it :=
  FL17_batch_obstructed fl17Chunk7_ok

theorem fl17Chunk7_len : fl17Chunk7.length = 77 := rfl

def fl17Chunks : List (List FL17Item) := [fl17Chunk0, fl17Chunk1, fl17Chunk2, fl17Chunk3, fl17Chunk4, fl17Chunk5, fl17Chunk6, fl17Chunk7]

def fl17All644 : List FL17Item := fl17Chunks.flatten

theorem fl17All644_length : fl17All644.length = 644 := by
  rw [fl17All644, List.length_flatten]
  simp only [fl17Chunks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    fl17Chunk0_len, fl17Chunk1_len, fl17Chunk2_len, fl17Chunk3_len, fl17Chunk4_len, fl17Chunk5_len, fl17Chunk6_len, fl17Chunk7_len]; rfl

theorem fl17_all644_obstructed : ∀ it ∈ fl17All644, FL17Obstructed it := by
  intro it hit
  rw [fl17All644, List.mem_flatten] at hit
  rcases hit with ⟨c, hc, hitc⟩
  simp only [fl17Chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fl17Chunk0_obstructed it hitc
  · exact fl17Chunk1_obstructed it hitc
  · exact fl17Chunk2_obstructed it hitc
  · exact fl17Chunk3_obstructed it hitc
  · exact fl17Chunk4_obstructed it hitc
  · exact fl17Chunk5_obstructed it hitc
  · exact fl17Chunk6_obstructed it hitc
  · exact fl17Chunk7_obstructed it hitc

end Ext.FL17All644
