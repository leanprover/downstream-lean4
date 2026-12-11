/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// A callback must capture only its cell, not a construction method's context
// containing the runtime: retired targets must allow that generation to collect.
function makeLeanCallback(cell) {
  return function virCallback(...args) {
    if (!cell.live) throw new Error("Vir callback belongs to a disposed runtime");
    return cell.runtime.callClosure(cell, args);
  };
}

export const objectValueMethods = {
  ownedObjectField(obj, index, label) {
    const field = this.exports.vir_obj_field(obj, index);
    if (field === 0) {
      throw new Error(`${label} field ${index} is unavailable`);
    }
    return field;
  },

  withOwnedObjectField(obj, index, label, callback) {
    const field = this.ownedObjectField(obj, index, label);
    try {
      return callback(field);
    } finally {
      this.exports.vir_obj_dec(field);
    }
  },

  withOwnedObjectFields(obj, indexes, label, callback) {
    const fields = [];
    try {
      for (const index of indexes) {
        fields.push(this.ownedObjectField(obj, index, label));
      }
      return callback(fields);
    } finally {
      this.releaseOwnedObjects(fields);
    }
  },

  makeObjectArrayFromOwnedElements(elementObjs, label) {
    let valuesPtr = 0;
    try {
      if (elementObjs.length !== 0) {
        valuesPtr = this.allocByteLength(
          elementObjs.length * 4,
          `${label} pointer array`,
        );
        this.writePointerArray(valuesPtr, elementObjs);
      }
      const sequenceObj = this.exports.vir_obj_array(
        valuesPtr,
        elementObjs.length,
      );
      if (sequenceObj === 0) {
        throw new Error(
          `${label} could not be lowered to a Lean array object`,
        );
      }
      elementObjs.length = 0;
      return sequenceObj;
    } finally {
      if (valuesPtr !== 0) {
        this.freeBytes(valuesPtr);
      }
    }
  },

  liftObjectFunction(type, obj, label) {
    return this.makeLeanObjectHandleTarget(obj, label, type, makeLeanCallback);
  },

  liftObjectConstructorList(obj, label, liftElement, { nilTag, consTag, headIndex, tailIndex }) {
    const values = [];
    let cursor = obj;
    let ownsCursor = false;
    try {
      while (true) {
        if (this.exports.vir_obj_is_scalar(cursor) !== 0) {
          const tag = this.exports.vir_obj_scalar_value(cursor) >>> 0;
          if (tag !== nilTag) {
            throw new Error(
              `${label} has unsupported Lean.List scalar tag ${tag}`,
            );
          }
          return values;
        }
        const tag = this.exports.vir_obj_tag(cursor);
        if (tag !== consTag) {
          throw new Error(
            `${label} has unsupported Lean.List constructor tag ${tag}`,
          );
        }
        const index = values.length;
        const head = this.ownedObjectField(cursor, headIndex, `${label}[${index}]`);
        try {
          values.push(liftElement(head, index));
        } finally {
          this.exports.vir_obj_dec(head);
        }

        let tail = this.ownedObjectField(
          cursor,
          tailIndex,
          `${label} tail after index ${index}`,
        );
        try {
          if (ownsCursor) {
            this.exports.vir_obj_dec(cursor);
          }
          cursor = tail;
          ownsCursor = true;
          tail = 0;
        } finally {
          if (tail !== 0) {
            this.exports.vir_obj_dec(tail);
          }
        }
      }
    } finally {
      if (ownsCursor) {
        this.exports.vir_obj_dec(cursor);
      }
    }
  },
};
